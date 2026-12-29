import OMAReductions.R_Green17_green_17_parts_ii_R3_H3_R1
import Mathlib
-- Adapted from Asad Shahab, Apache-2.0, https://github.com/Asad-Shahab/math-results/tree/6c50b9b112f7836a7ce1d2883a181dec80e10609
open OMA.R_Green17_green_17_parts_ii_R3_H3_R1
noncomputable section
variable [invHyp : Fact (let a := Real.sqrt (3/2)
  let b := Real.sqrt (1/2)
  let s (k x : Fin 3) := if k=0 then (1:ℝ) else if k=1 then
    (if x=0 then a else if x=1 then -a else 0) else (if x=2 then -2*b else b)
  ∀ ε : ℝ, 0<ε → ∃ D : ℕ, ∃ δ : ℝ, 0<δ ∧
  ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
  (∀ x, ‖f x‖≤1) → (∀ x, ‖g x‖≤1) → (∀ x, ‖h x‖≤1) →
  ε ≤ ‖∑ x, ∑ z, ∑ y, ((∏ i, if (y i=x i ∧ z i=x i) ∨ (y i=x i+1 ∧ z i=x i+2)
    then 1/6 else 0 : ℝ) : ℂ) * (g y * f x * h z)‖ →
  let w := (∏ _i : Fin n, 1/3 : ℝ)
  ∃ P : {p : Fin n → Fin 3 → ℂ // ∀ i x, ‖p i x‖=1}, ∃ L : (Fin n → Fin 3) → ℂ,
    (∀ i, P.val i 0=1) ∧
    (∀ k : Fin n → Fin 3, D < (Finset.univ.filter fun i => k i ≠ 0).card →
       ∑ x, (w:ℂ) * (L x * star ((∏ i, s (k i) (x i) : ℝ) : ℂ)) = 0) ∧
    (∑ x, w * ‖L x‖^2) ≤ 1 ∧
    δ ≤ ‖∑ x, (w:ℂ) * (f x * star (L x * ∏ i, P.val i (x i)))‖)] [termHyp : Fact (∀ U, U ∈ (terminalFilters catalogueLaws.exists.choose).exists.choose)] [hitHyp : Fact (catalogueLaws.exists.choose ⊆ hittingLaws.exists.choose)]
omit invHyp termHyp hitHyp
section
open scoped BigOperators
namespace Green17.CharacteristicQuantization
open Classical
variable {Ω : Type*} [Fintype Ω]
noncomputable def clip (M : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ M then z else 0
noncomputable def corr (w : Ω → ℝ) (R V : Ω → ℂ) : ℂ :=
  ∑ x, (w x : ℂ) * R x * star (V x)
noncomputable def energy (w : Ω → ℝ) (V : Ω → ℂ) : ℝ :=
  ∑ x, w x * ‖V x‖^2
theorem clip_norm_le (M : ℝ) (z : ℂ) : ‖clip M z‖ ≤ ‖z‖ := by
  unfold clip
  split <;> simp
theorem clip_error_le (M : ℝ) (hM : 0 < M) (z : ℂ) :
    ‖z - clip M z‖ ≤ ‖z‖^2/M := by
  unfold clip
  split_ifs with hz
  · simp
    positivity
  · rw [sub_zero,le_div_iff₀ hM,pow_two]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hz) (norm_nonneg _)
theorem corr_error_le (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (R V U : Ω → ℂ) :
    ‖corr w R V - corr w R U‖ ≤ ∑ x, w x * ‖R x‖ * ‖V x-U x‖ := by
  unfold corr
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_sub, ← star_sub, Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hw x), Complex.star_def, Complex.norm_conj]
theorem corr_clip_error (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (R V : Ω → ℂ)
    (B M : ℝ) (hB : 0 ≤ B) (hR : ∀ x, ‖R x‖ ≤ B) (hM : 0 < M)
    (hV : energy w V ≤ 1) :
    ‖corr w R V - corr w R (fun x => clip M (V x))‖ ≤ B/M := by
  refine (corr_error_le w hw R V _).trans ?_
  calc
    _ ≤ ∑ x, w x * B * (‖V x‖^2/M) := by
      apply Finset.sum_le_sum
      intro x _
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hR x) (clip_error_le M hM (V x)) (norm_nonneg _) hB) (hw x)
    _ = (B/M) * energy w V := by
      unfold energy
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hV (div_nonneg hB hM.le)).trans_eq (mul_one _)
noncomputable def binValue (q : ℝ) (ij : ℤ × ℤ) : ℂ :=
  ⟨q*(ij.1 : ℝ),q*(ij.2 : ℝ)⟩
noncomputable def bins (M q : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌊-M/q⌋ ⌊M/q⌋ ×ˢ Finset.Icc ⌊-M/q⌋ ⌊M/q⌋
theorem coord_round_error (q u : ℝ) (hq : 0 < q) : |u-q*(⌊u/q⌋ : ℤ)| ≤ q := by
  have hh : q*(⌊u/q⌋ : ℤ) ≤ u := by
    rw [mul_comm]
    exact (le_div_iff₀ hq).mp (Int.floor_le _)
  have hs := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one (u/q))
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  nlinarith
end Green17.CharacteristicQuantization
end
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
open scoped BigOperators
namespace Green17
noncomputable def finiteWeightedInner {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) : ℂ :=
  ∑ a, (w a : ℂ) * (f a * star (g a))
theorem finiteWeightedInner_self {A : Type*} [Fintype A]
    (w : A → ℝ) (f : A → ℂ) :
    finiteWeightedInner w f f = ((∑ a, w a * ‖f a‖ ^ 2 : ℝ) : ℂ) := by
  unfold finiteWeightedInner
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ring
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def wordProductTest {I S : Type*} [Fintype I]
    (p : I → S → ℂ) (z : I → S) : ℂ :=
  ∏ i, p i (z i)
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem finiteWeightedInner_norm_sq_le_weightedSq {A : Type*} [Fintype A]
    (u : A → ℝ) (f p : A → ℂ) (hu : ∀ a, 0 ≤ u a) :
    ‖finiteWeightedInner u f p‖^2 ≤
      (∑ a, u a * ‖f a‖^2) * (∑ a, u a * ‖p a‖^2) := by
  have htri : ‖finiteWeightedInner u f p‖ ≤ ∑ a, u a * (‖f a‖ * ‖p a‖) := by
    unfold finiteWeightedInner
    refine (norm_sum_le _ _).trans ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu a)]
  have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ u
    (fun a => ‖f a‖ * ‖p a‖) (fun a => ‖f a‖^2) (fun a => ‖p a‖^2)
    (fun a _ => hu a) (fun a _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun a _ => sq_nonneg _) (fun a _ => sq_nonneg _)
    (fun a _ => by rw [mul_pow])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace FiniteFactorEnergy
open Classical
variable {X Y Z : Type*} [Fintype X]
noncomputable def cellMass (w : X → ℝ) (a : X → Y) (y : Y) : ℝ :=
  ∑ x, if a x = y then w x else 0
noncomputable def cellMean (w f : X → ℝ) (a : X → Y) (y : Y) : ℝ :=
  (∑ x, if a x = y then w x * f x else 0) / cellMass w a y
theorem cellMean_nonneg (w f : X → ℝ) (a : X → Y) (y : Y)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ cellMean w f a y := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => by split <;> simp [mul_nonneg (hw x) (hf x)]
  · exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]
theorem cellMean_le_one (w f : X → ℝ) (a : X → Y) (y : Y)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, f x ≤ 1) : cellMean w f a y ≤ 1 := by
  let m := cellMass w a y
  have hm : 0 ≤ m := Finset.sum_nonneg fun x _ => by split <;> simp [hw]
  by_cases h : m = 0
  · simp [cellMean,show cellMass w a y = 0 from h]
  · apply (div_le_iff₀ (lt_of_le_of_ne hm (Ne.symm h))).2
    rw [one_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : a x = y
    · simp only [hx,ite_true]
      exact mul_le_of_le_one_right (hw x) (hf x)
    · simp [hx]
theorem cellMean_balance (w f : X → ℝ) (a : X → Y) (y : Y)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x, if a x = y then w x * (f x - cellMean w f a y) else 0) = 0 := by
  let m := cellMass w a y
  let W (x : X) := if a x = y then w x else 0
  have hw' (x : X) : 0 ≤ W x := by by_cases h : a x = y <;> simp [W,h,hw]
  have hsum : ∑ x, W x = m := rfl
  have hs : (∑ x, if a x = y then w x * (f x-cellMean w f a y) else 0) =
      (∑ x, W x*f x) - m * cellMean w f a y := by
    rw [← hsum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : a x = y <;> simp [W,hx,mul_sub]
  rw [hs]
  by_cases hm : m = 0
  · have hz (x : X) : W x = 0 := by
      have h := Finset.single_le_sum (fun x _ => hw' x) (Finset.mem_univ x)
      rw [hsum,hm] at h
      exact le_antisymm h (hw' x)
    simp [hz,hm]
  · have he : m * cellMean w f a y = ∑ x, W x*f x := by
      unfold cellMean
      change m * ((_ : ℝ) / m) = _
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hm]
      exact Finset.sum_congr rfl fun x _ => by by_cases hx : a x = y <;> simp [W,hx]
    rw [he,sub_self]
theorem residual_orthogonal [Fintype Y] (w f : X → ℝ) (a : X → Y) (g : Y → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x * (f x - cellMean w f a (a x)) * g (a x)) = 0 := by
  calc
    _ = ∑ x, ∑ y : Y, if a x = y then w x * (f x-cellMean w f a y)*g y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.sum_ite_eq]
    _ = ∑ y : Y, (∑ x, if a x = y then w x * (f x-cellMean w f a y) else 0)*g y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : a x = y <;> simp [hx]
    _ = 0 := by simp [cellMean_balance w f a _ hw]
theorem refine_energy [Fintype Y] [Fintype Z] (w f : X → ℝ) (a : X → Y) (b : X → Z)
    (forget : Z → Y) (hsub : ∀ x, forget (b x) = a x) (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x * (cellMean w f b (b x))^2) =
      (∑ x, w x * (cellMean w f a (a x))^2) +
      ∑ x, w x * (cellMean w f b (b x)-cellMean w f a (a x))^2 := by
  let g (x : X) := cellMean w f a (a x)
  let h (x : X) := cellMean w f b (b x)
  have H₁ := residual_orthogonal w f a (cellMean w f a) hw
  have H₂ := residual_orthogonal w f b (fun z => cellMean w f a (forget z)) hw
  simp only [hsub] at H₂
  have he : (∑ x, w x * (h x-g x)*g x) = 0 := by
    calc
      _ = (∑ x, w x * (f x-g x)*g x)-(∑ x, w x * (f x-h x)*g x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [H₁,H₂,sub_self]
  calc
    _ = (∑ x, w x *(g x)^2) + (∑ x, w x *(h x-g x)^2) +
        2*(∑ x, w x *(h x-g x)*g x) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by dsimp [h,g]; ring
    _ = _ := by rw [he,mul_zero,add_zero]
end FiniteFactorEnergy
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace FiniteFactorEnergy
open Classical
theorem residual_orthogonal_complex {X Z : Type*} [Fintype X] [Fintype Z]
    (w f : X → ℝ) (b : X → Z) (v : Z → ℂ) (hw : ∀ x, 0 ≤ w x) :
    finiteWeightedInner w (fun x => ((f x-cellMean w f b (b x) : ℝ) : ℂ)) (fun x => v (b x)) = 0 := by
  have hre := residual_orthogonal w f b (fun z => (v z).re) hw
  have him := residual_orthogonal w f b (fun z => (v z).im) hw
  apply Complex.ext
  · simpa [finiteWeightedInner, Complex.re_sum, Complex.re_ofReal_mul, Complex.conj_re,mul_assoc]
      using hre
  · have H : ∑ x, -(w x * (f x-cellMean w f b (b x)) * (v (b x)).im) = 0 := by
      rw [Finset.sum_neg_distrib,him,neg_zero]
    simpa [finiteWeightedInner, Complex.im_sum, Complex.im_ofReal_mul, Complex.conj_im,mul_neg,mul_assoc]
      using H
theorem refine_energy_gain {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (w f : X → ℝ) (a : X → Y) (b : X → Z) (forget : Z → Y)
    (hsub : ∀ x, forget (b x) = a x) (hw : ∀ x, 0 ≤ w x) (v : Z → ℂ)
    (η M : ℝ) (hη : 0 ≤ η) (hM : 0 < M)
    (hV : ∑ x, w x * ‖v (b x)‖^2 ≤ M)
    (hcor : η ≤ ‖finiteWeightedInner w (fun x => ((f x-cellMean w f a (a x) : ℝ) : ℂ))
      (fun x => v (b x))‖) :
    (∑ x, w x * (cellMean w f a (a x))^2) + η^2/M ≤
      ∑ x, w x * (cellMean w f b (b x))^2 := by
  let R (x : X) : ℂ := ((cellMean w f b (b x)-cellMean w f a (a x) : ℝ) : ℂ)
  let V (x : X) := v (b x)
  have hR : finiteWeightedInner w (fun x => ((f x-cellMean w f a (a x) : ℝ):ℂ)) V =
      finiteWeightedInner w R V := by
    have H := residual_orthogonal_complex w f b v hw
    have he : finiteWeightedInner w (fun x => ((f x-cellMean w f a (a x) : ℝ):ℂ)) V =
        finiteWeightedInner w (fun x => ((f x-cellMean w f b (b x) : ℝ):ℂ)) V +
          finiteWeightedInner w R V := by
      unfold finiteWeightedInner
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [R,Complex.ofReal_sub]
      ring
    rw [he,H,zero_add]
  rw [hR] at hcor
  let E := ∑ x, w x * ‖R x‖^2
  have he : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have HC := finiteWeightedInner_norm_sq_le_weightedSq w R V hw
  have HH := (pow_le_pow_left₀ hη hcor 2).trans (HC.trans (mul_le_mul_of_nonneg_left hV he))
  have Hη : η^2/M ≤ E := (div_le_iff₀ hM).2 HH
  have hE : E = ∑ x, w x * (cellMean w f b (b x)-cellMean w f a (a x))^2 := by
    unfold E R
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [refine_energy w f a b forget hsub hw]
  exact add_le_add_right (Hη.trans_eq hE) _
end FiniteFactorEnergy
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
open scoped BigOperators
namespace Green17
theorem sum_two_words_prod {I X Y R : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    [CommSemiring R] (k : I → X → Y → R) :
    (∑ x : I → X, ∑ y : I → Y, ∏ i, k i (x i) (y i)) =
      ∏ i, ∑ x : X, ∑ y : Y, k i x y := by
  classical
  calc
    _ = ∑ x : I → X, ∏ i, ∑ y : Y, k i (x i) y := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Fintype.prod_sum (fun i y => k i (x i) y)).symm
    _ = _ := (Fintype.prod_sum (fun i x => ∑ y, k i x y)).symm
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def leftMass {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (x : X) : ℝ :=
  ∑ l, ∑ y, w l x y
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def productAtomMass {I L X Y : Type*} [Fintype I]
    (w : I → L → X → Y → ℝ) (l : I → L) (x : I → X) (y : I → Y) : ℝ :=
  ∏ i, w i (l i) (x i) (y i)
theorem productAtomMass_left {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype Y] (w : I → L → X → Y → ℝ) (x : I → X) :
    leftMass (productAtomMass w) x = ∏ i, leftMass (w i) (x i) :=
  sum_two_words_prod (fun i l y => w i l (x i) y)
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def ternaryBaseMass (y x z : Sym3) : ℝ :=
  if ternaryAtomSupport x y z then 1/6 else 0
theorem ternaryBaseMass_nonneg (y x z : Sym3) :
    0 ≤ ternaryBaseMass y x z := by
  unfold ternaryBaseMass
  split <;> norm_num
theorem ternaryBaseMass_left_uniform (a : Sym3) : leftMass ternaryBaseMass a = 1/3 := by
  fin_cases a <;> norm_num +decide [leftMass, Fin.sum_univ_succ, ternaryBaseMass, ternaryAtomSupport]
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem product_word_role_marginal {I A B : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] [DecidableEq B]
    (w : I → A → ℝ) (role : A → B) (F : (I → B) → ℝ) :
    (∑ x : I → A, (∏ i, w i (x i)) * F (fun i => role (x i))) =
      ∑ y : I → B, (∏ i, ∑ a : A, if role a = y i then w i a else 0) * F y := by
  classical
  let g (i : I) (a : A) (b : B) := if role a = b then w i a else 0
  calc
    _ = ∑ x : I → A, ∑ y : I → B, (∏ i, g i (x i) (y i)) * F y := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      rw [Finset.sum_eq_single (fun i => role (x i))]
      · simp [g]
      · intro y _ hy
        obtain ⟨i,hi⟩ : ∃ i, role (x i) ≠ y i := by
          by_contra h
          push Not at h
          exact hy (funext fun i => (h i).symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (show g i (x i) (y i) = 0 by simp [g,hi]), zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim
    _ = ∑ y : I → B, ∑ x : I → A, (∏ i, g i (x i) (y i)) * F y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i a => g i a (y i))]
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def tensorCorr {I L X Y : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ) : ℂ :=
  ∑ x, ∑ y, ∑ l, (productAtomMass (fun _ : I => w) l x y : ℂ) * (f l * g x * h y)
theorem tensorCorr_swap_left {I L X Y : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ) :
    tensorCorr w f g h = tensorCorr (fun x l y => w l x y) g f h := by
  unfold tensorCorr
  calc
    _ = ∑ x, ∑ l, ∑ y, (productAtomMass (fun _ : I => w) l x y : ℂ) * (f l * g x * h y) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ x, ∑ y, (productAtomMass (fun _ : I => w) l x y : ℂ) * (f l * g x * h y) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      simp only [productAtomMass]
      ring
theorem tensorCorr_swap_endpoints {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ) :
    tensorCorr w f g h = tensorCorr (fun l y x => w l x y) f h g := by
  unfold tensorCorr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro l _
  simp only [productAtomMass]
  ring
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
open Classical
abbrev UnitPhaseWord (I S : Type*) := {P : I → S → ℂ // ∀ i a, ‖P i a‖ = 1}
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def tensorWordMass {A : Type*} {n : ℕ}
    (u : A → ℝ) (x : Fin n → A) : ℝ := ∏ i, u (x i)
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
theorem ternaryNoiseScore_complete (x y : Fin 3) :
    (∑ k, ternaryNoiseWeight y*(ternaryNoiseScore k x * ternaryNoiseScore k y)) =
      if x=y then 1 else 0 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  fin_cases x <;> fin_cases y <;>
    norm_num +decide [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore] <;> nlinarith
noncomputable def ternaryWordScore {n : ℕ}
    (k x : Fin n → Fin 3) : ℝ := ∏ i, ternaryNoiseScore (k i) (x i)
def ternaryWordDegree {n : ℕ} (k : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter fun i => k i ≠ 0).card
theorem ternaryWordScore_orthogonal
    {n : ℕ} (k l : Fin n → Fin 3) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * (ternaryWordScore k x * ternaryWordScore l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [tensorWordMass,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => ternaryNoiseWeight x *
    (ternaryNoiseScore (k i) x * ternaryNoiseScore (l i) x))]
  simp only [ternaryNoiseScore_orthogonal]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem ternaryWordScore_complete {n : ℕ}
    (x y : Fin n → Fin 3) :
    (∑ k, tensorWordMass (ternaryNoiseWeight) y *
      (ternaryWordScore k x * ternaryWordScore k y)) =
      if x=y then 1 else 0 := by
  classical
  simp only [tensorWordMass,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => ternaryNoiseWeight (y i) *
    (ternaryNoiseScore k (x i) * ternaryNoiseScore k (y i)))]
  simp only [ternaryNoiseScore_complete]
  by_cases h : x=y
  · subst y
    simp
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! contra
      exact h (funext contra)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
noncomputable def ternaryWordCoeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (k : Fin n → Fin 3) : ℝ :=
  ∑ x, tensorWordMass (ternaryNoiseWeight) x * f x * ternaryWordScore k x
theorem ternaryWordScore_expansion {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :
    f x = ∑ k, ternaryWordCoeff f k * ternaryWordScore k x := by
  classical
  symm
  unfold ternaryWordCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, f y * (∑ k, tensorWordMass (ternaryNoiseWeight) y *
      (ternaryWordScore k x * ternaryWordScore k y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [ternaryWordScore_complete]
theorem ternaryWordCoeff_parseval {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * (f x)^2) = ∑ k, (ternaryWordCoeff f k)^2 := by
  classical
  let c := ternaryWordCoeff f
  let u := tensorWordMass (n := n) (ternaryNoiseWeight)
  let φ := ternaryWordScore (n := n)
  calc
    _ = ∑ x, u x * (f x * ∑ k, c k*φ k x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← ternaryWordScore_expansion f x,pow_two]
    _ = ∑ k, c k * ∑ x, u x*f x*φ k x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two]
      rfl
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
noncomputable def ternaryComplexCoefficientEnergy {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) : ℝ :=
  (ternaryWordCoeff (fun x => (f x).re) k)^2 + (ternaryWordCoeff (fun x => (f x).im) k)^2
theorem ternaryComplexEnergy_parseval {n : ℕ} (f : (Fin n → Fin 3) → ℂ) :
    ∑ k, ternaryComplexCoefficientEnergy f k =
      ∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x‖^2 := by
  unfold ternaryComplexCoefficientEnergy
  rw [Finset.sum_add_distrib, ← ternaryWordCoeff_parseval, ← ternaryWordCoeff_parseval,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_add,Complex.sq_norm,Complex.normSq_apply]
  ring
end Green17
end
section
open scoped BigOperators
namespace Green17
open Classical
noncomputable def complexTernaryMode {n : ℕ} (k x : Fin n → Fin 3) : ℂ :=
  (ternaryWordScore k x : ℂ)
noncomputable def complexTernaryCoeff {n : ℕ} (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) : ℂ :=
  finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f (complexTernaryMode k)
noncomputable def ternaryDegreeProject {n : ℕ}
    (D : ℕ) (f : (Fin n → Fin 3) → ℂ) (x : Fin n → Fin 3) : ℂ :=
  ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
    complexTernaryCoeff f k * complexTernaryMode k x
theorem complexTernaryMode_orthogonal {n : ℕ} (k l : Fin n → Fin 3) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (complexTernaryMode k) (complexTernaryMode l) =
      if k = l then 1 else 0 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (ternaryWordScore_orthogonal k l)
  simpa [finiteWeightedInner,complexTernaryMode,Complex.ofReal_sum,Complex.ofReal_mul,apply_ite] using h
theorem complexTernaryCoeff_norm_sq {n : ℕ} (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) :
    ‖complexTernaryCoeff f k‖^2 = ternaryComplexCoefficientEnergy f k := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hr : (complexTernaryCoeff f k).re = ternaryWordCoeff (fun x => (f x).re) k := by
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.re_sum,Complex.re_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [Complex.mul_re,mul_assoc]
  have hi : (complexTernaryCoeff f k).im = ternaryWordCoeff (fun x => (f x).im) k := by
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.im_sum,Complex.im_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [Complex.mul_im,mul_assoc]
  rw [hr,hi]
  unfold ternaryComplexCoefficientEnergy
  ring
theorem finiteWeightedInner_sum_right_set {X K : Type*} [Fintype X]
    (w : X → ℝ) (f : X → ℂ) (u : K → ℂ) (v : K → X → ℂ) (s : Finset K) :
    finiteWeightedInner w f (fun x => ∑ k ∈ s, u k * v k x) =
      ∑ k ∈ s, star (u k) * finiteWeightedInner w f (v k) := by
  unfold finiteWeightedInner
  simp only [star_sum,star_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  ring
theorem finiteWeightedInner_sum_left_set {X K : Type*} [Fintype X]
    (w : X → ℝ) (f : X → ℂ) (u : K → ℂ) (v : K → X → ℂ) (s : Finset K) :
    finiteWeightedInner w (fun x => ∑ k ∈ s, u k * v k x) f =
      ∑ k ∈ s, u k * finiteWeightedInner w (v k) f := by
  unfold finiteWeightedInner
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  ring
theorem ternaryProject_inner_mode {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) :
    finiteWeightedInner (tensorWordMass ternaryNoiseWeight) (ternaryDegreeProject D f) (complexTernaryMode k) =
      if ternaryWordDegree k ≤ D then complexTernaryCoeff f k else 0 := by
  unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_left_set]
  simp only [complexTernaryMode_orthogonal,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_filter,
    Finset.mem_univ,true_and]
theorem ternaryProject_norm {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2) =
      (∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D), ternaryComplexCoefficientEnergy f k) := by
  apply Complex.ofReal_injective
  rw [← finiteWeightedInner_self]
  conv_lhs => arg 3; unfold ternaryDegreeProject
  rw [finiteWeightedInner_sum_right_set,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ternaryProject_inner_mode,if_pos (Finset.mem_filter.mp hk).2,
    ← complexTernaryCoeff_norm_sq,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rfl
include invHyp in
theorem ternary_global_inverse_product_correlation (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        ∃ P : UnitPhaseWord (Fin n) (Fin 3), ∃ L : (Fin n → Fin 3) → ℂ,
          (∀ i, P.val i 0 = 1) ∧
          (∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0) ∧
          (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1 ∧
          δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight) f
            (fun x => L x * wordProductTest P.val x)‖ :=
  invHyp.out ε hε
end Green17
end
section
open scoped BigOperators
namespace Green17
namespace CharacteristicRefinement
open FiniteFactorEnergy CharacteristicQuantization
open Classical
noncomputable def factorEnergy {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) : ℝ :=
  ∑ x, w x * (cellMean w f a (a x))^2
noncomputable def residual {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (x : X) : ℂ :=
  ((f x - cellMean w f a (a x) : ℝ) : ℂ)
theorem residual_unit_bound {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : X) :
    ‖residual w f a x‖ ≤ 1 := by
  have h₀ := cellMean_nonneg w f a (a x) hw hf0
  have h₁ := cellMean_le_one w f a (a x) hw hf1
  rw [residual,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hf0 x,hf1 x]
theorem factorEnergy_mem {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    0 ≤ factorEnergy w f a ∧ factorEnergy w f a ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  · rw [← hw1]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ ≤ w x * (1 : ℝ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (cellMean_nonneg w f a _ hw hf0) (cellMean_le_one w f a _ hw hf1) 2) (hw x)
      _ = _ := by simp
abbrev TWord (n : ℕ) := Fin n → Fin 3
theorem ternaryWordMass_mem (n : ℕ) :
    (∀ x : TWord n, 0 ≤ tensorWordMass ternaryNoiseWeight x) ∧
      (∑ x : TWord n, tensorWordMass ternaryNoiseWeight x) = 1 := by
  constructor
  · intro x
    exact Finset.prod_nonneg fun i _ => by norm_num [ternaryNoiseWeight]
  · unfold tensorWordMass
    rw [← Fintype.prod_sum (fun _ : Fin n => ternaryNoiseWeight)]
    simp [ternaryNoiseWeight]
end CharacteristicRefinement
end Green17
end
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Filter FiniteFactorEnergy
open Classical
noncomputable def cellMoment {X Y : Type*} [Fintype X]
    (w f : X → ℝ) (a : X → Y) (y : Y) : ℝ :=
  ∑ x, if a x = y then w x*f x else 0
theorem cellMoment_mem {X Y : Type*} [Fintype X] (w f : X → ℝ) (a : X → Y)
    (hw : ∀ x, 0 ≤ w x) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (y : Y) :
    0 ≤ cellMoment w f a y ∧ cellMoment w f a y ≤ cellMass w a y := by
  constructor
  · exact Finset.sum_nonneg fun x _ => by
      split <;> simp [mul_nonneg (hw x) (hf0 x)]
  · apply Finset.sum_le_sum
    intro x _
    split <;> simp [mul_le_of_le_one_right (hw x) (hf1 x)]
theorem factorEnergy_eq_moment_table {X Y : Type*} [Fintype X] [Fintype Y]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) :
    factorEnergy w f a = ∑ y, (cellMoment w f a y)^2 / cellMass w a y := by
  let G := cellMean w f a
  have hz := residual_orthogonal w f a G hw
  have h₁ : factorEnergy w f a = ∑ x, w x*f x*G (a x) := by
    unfold factorEnergy
    have hh : (∑ x, w x * (f x-G (a x)) * G (a x)) =
        (∑ x, w x*f x*G (a x)) - (∑ x, w x*(G (a x))^2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hh] at hz
    exact (sub_eq_zero.mp hz).symm
  rw [h₁]
  calc
    _ = ∑ x, ∑ y : Y, if a x = y then w x*f x*G y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.sum_ite_eq]
    _ = ∑ y, (cellMoment w f a y)^2 / cellMass w a y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      have hs : (∑ x, if a x = y then w x*f x*G y else 0) = cellMoment w f a y * G y := by
        unfold cellMoment
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : a x = y <;> simp [h]
      rw [hs]
      change cellMoment w f a y * (cellMoment w f a y / cellMass w a y) = _
      rw [← mul_div_assoc,pow_two]
theorem cell_table_energy_mem {p m : ℝ} (h₀ : 0 ≤ m) (hm : m ≤ p) :
    0 ≤ m^2/p ∧ m^2/p ≤ p := by
  have hp : 0 ≤ p := h₀.trans hm
  refine ⟨div_nonneg (sq_nonneg _) hp,?_⟩
  rcases hp.eq_or_lt with hz | hz
  · simp [← hz]
  · exact (div_le_iff₀ hz).mpr ((pow_le_pow_left₀ h₀ hm 2).trans_eq (pow_two _))
theorem tendsto_cell_table_energy {ι : Type*} {l : Filter ι}
    {p m : ι → ℝ} {p₀ m₀ : ℝ}
    (hp : Tendsto p l (𝓝 p₀)) (hm : Tendsto m l (𝓝 m₀))
    (hbounds : ∀ᶠ i in l, 0 ≤ m i ∧ m i ≤ p i) :
    Tendsto (fun i => (m i)^2/(p i)) l (𝓝 (m₀^2/p₀)) := by
  by_cases hzero : p₀ = 0
  · subst p₀
    simp only [div_zero]
    apply squeeze_zero' _ _ hp
    · exact hbounds.mono fun i h => (cell_table_energy_mem h.1 h.2).1
    · exact hbounds.mono fun i h => (cell_table_energy_mem h.1 h.2).2
  · exact (hm.pow 2).div hp hzero
theorem tendsto_finite_table_energy {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {p m : ι → Y → ℝ} {p₀ m₀ : Y → ℝ}
    (hp : ∀ y, Tendsto (fun i => p i y) l (𝓝 (p₀ y)))
    (hm : ∀ y, Tendsto (fun i => m i y) l (𝓝 (m₀ y)))
    (hbound : ∀ y, ∀ᶠ i in l, 0 ≤ m i y ∧ m i y ≤ p i y) :
    Tendsto (fun i => ∑ y, (m i y)^2/(p i y)) l (𝓝 (∑ y, (m₀ y)^2/(p₀ y))) :=
  tendsto_finsetSum _ fun y _ => tendsto_cell_table_energy (hp y) (hm y) (hbound y)
theorem tendsto_factorEnergy_of_tables {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (w f : ∀ i, X i → ℝ) (a : ∀ i, X i → Y)
    (hw : ∀ i x, 0 ≤ w i x) (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1)
    (p₀ m₀ : Y → ℝ)
    (hp : ∀ y, Tendsto (fun i => cellMass (w i) (a i) y) l (𝓝 (p₀ y)))
    (hm : ∀ y, Tendsto (fun i => cellMoment (w i) (f i) (a i) y) l (𝓝 (m₀ y))) :
    Tendsto (fun i => factorEnergy (w i) (f i) (a i)) l (𝓝 (∑ y, (m₀ y)^2/(p₀ y))) := by
  simpa only [factorEnergy_eq_moment_table _ _ _ (hw _)] using
    (tendsto_finite_table_energy hp hm (fun y => Filter.Eventually.of_forall
      (fun i => cellMoment_mem _ _ _ (hw i) (hf0 i) (hf1 i) y)))
end Green17.CharacteristicRefinement
end
section
open scoped BigOperators
namespace Green17.CharacteristicRefinement
open Green17 FiniteFactorEnergy CharacteristicQuantization
open Classical
structure TernaryCharacteristicTuple (n D r : ℕ) (δ : ℝ) where
  phases : Fin r → UnitPhaseWord (Fin n) (Fin 3)
  lows : Fin r → TWord n → ℂ
  label : TWord n → Fin r → ↥(bins (4/δ) (δ/8))
  anchored : ∀ j i, (phases j).val i 0 = 1
  degreeBound : ∀ j k, D < ternaryWordDegree k → complexTernaryCoeff (lows j) k = 0
  lowEnergy : ∀ j, (∑ x, tensorWordMass ternaryNoiseWeight x * ‖lows j x‖^2) ≤ 1
  approximation : ∀ j x,
    ‖clip (4/δ) (lows j x * wordProductTest (phases j).val x)-
      binValue (δ/8) (label x j).val‖ ≤ δ/4
noncomputable def TernaryCharacteristicTuple.empty (n D : ℕ) (δ : ℝ) :
    TernaryCharacteristicTuple n D 0 δ where
  phases := Fin.elim0
  lows := Fin.elim0
  label := fun _ => Fin.elim0
  anchored := fun j => Fin.elim0 j
  degreeBound := fun j => Fin.elim0 j
  lowEnergy := fun j => Fin.elim0 j
  approximation := fun j => Fin.elim0 j
noncomputable def TernaryCharacteristicTuple.extend {n D r : ℕ} {δ : ℝ}
    (A : TernaryCharacteristicTuple n D r δ)
    (P : UnitPhaseWord (Fin n) (Fin 3)) (L : TWord n → ℂ)
    (b : TWord n → ↥(bins (4/δ) (δ/8)))
    (hP : ∀ i, P.val i 0 = 1)
    (hL : ∀ k, D < ternaryWordDegree k → complexTernaryCoeff L k = 0)
    (hLE : (∑ x, tensorWordMass ternaryNoiseWeight x * ‖L x‖^2) ≤ 1)
    (hb : ∀ x, ‖clip (4/δ) (L x * wordProductTest P.val x)-binValue (δ/8) (b x).val‖ ≤ δ/4) :
    TernaryCharacteristicTuple n D (r+1) δ where
  phases := Fin.snoc A.phases P
  lows := Fin.snoc A.lows L
  label x := Fin.snoc (A.label x) (b x)
  anchored := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hP
    | cast j => simpa using A.anchored j
  degreeBound := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hL
    | cast j => simpa using A.degreeBound j
  lowEnergy := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hLE
    | cast j => simpa using A.lowEnergy j
  approximation := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hb
    | cast j => simpa using A.approximation j
theorem bounded_energy_induction (S : ℕ → Type*) (E : ∀ r, S r → ℝ)
    (Good : ∀ r, S r → Prop) (start : S 0) (c : ℝ)
    (h0 : 0 ≤ E 0 start) (hcap : ∀ r a, E r a ≤ 1)
    (step : ∀ r a, ¬ Good r a → ∃ b : S (r+1), E r a+c ≤ E (r+1) b) :
    ∀ N : ℕ, 1 < (N : ℝ)*c → ∃ (r : ℕ) (_ : r ≤ N) (a : S r), Good r a := by
  intro N hN'
  have run (k : ℕ) : (∃ (r : ℕ) (_ : r ≤ k) (a : S r), Good r a) ∨
      ∃ a : S k, (k : ℝ)*c ≤ E k a := by
    induction k with
    | zero => exact Or.inr ⟨start,by simpa using h0⟩
    | succ k ih =>
      rcases ih with ⟨r,hr,a,ha⟩ | ⟨a,ha⟩
      · exact Or.inl ⟨r,hr.trans (Nat.le_succ _),a,ha⟩
      by_cases hg : Good k a
      · exact Or.inl ⟨k,Nat.le_succ _,a,hg⟩
      · obtain ⟨b,hb⟩ := step k a hg
        refine Or.inr ⟨b,?_⟩
        rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add_left ha c).trans hb
  rcases run N with h | ⟨a,ha⟩
  · exact h
  · exact (not_le_of_gt hN' (ha.trans (hcap N a))).elim
end Green17.CharacteristicRefinement
end
section
open scoped BigOperators
namespace Green17.CharacteristicQuantization
open Classical
noncomputable def shiftedBin (o₁ o₂ q : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊(z.re-o₁)/q⌋,⌊(z.im-o₂)/q⌋)
noncomputable def shiftedBins (M o₁ o₂ q : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌊(-M-o₁)/q⌋ ⌊(M-o₁)/q⌋ ×ˢ Finset.Icc ⌊(-M-o₂)/q⌋ ⌊(M-o₂)/q⌋
noncomputable def shiftedValue (o₁ o₂ q : ℝ) (j : Option (ℤ × ℤ)) : ℂ :=
  match j with
  | none => 0
  | some ij => ⟨o₁+q*(ij.1 : ℝ),o₂+q*(ij.2 : ℝ)⟩
noncomputable def shiftedLabel (M o₁ o₂ q : ℝ) (z : ℂ) : Option (ℤ × ℤ) :=
  if ‖z‖ ≤ M then some (shiftedBin o₁ o₂ q z) else none
theorem shiftedBin_mem (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) (hz : ‖z‖ ≤ M) :
    shiftedBin o₁ o₂ q z ∈ shiftedBins M o₁ o₂ q := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hr.1 _) hq.le),
      Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hr.2 _) hq.le)⟩,
    Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hi.1 _) hq.le),
      Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hi.2 _) hq.le)⟩⟩
noncomputable def shiftedFiniteLabel (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) :
    Option ↥(shiftedBins M o₁ o₂ q) :=
  if h : ‖z‖ ≤ M then some ⟨shiftedBin o₁ o₂ q z,shiftedBin_mem M o₁ o₂ q hq z h⟩ else none
theorem shiftedFiniteLabel_val (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) :
    (shiftedFiniteLabel M o₁ o₂ q hq z).map Subtype.val = shiftedLabel M o₁ o₂ q z := by
  by_cases h : ‖z‖ ≤ M <;> simp [shiftedFiniteLabel,shiftedLabel,h]
theorem shifted_approximation (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) :
    ‖clip M z - shiftedValue o₁ o₂ q (shiftedLabel M o₁ o₂ q z)‖ ≤ 2*q := by
  by_cases hz : ‖z‖ ≤ M
  · simp only [clip,shiftedLabel,hz,ite_true,shiftedValue]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |z.re-(o₁+q*(⌊(z.re-o₁)/q⌋ : ℤ))| +
      |z.im-(o₂+q*(⌊(z.im-o₂)/q⌋ : ℤ))| ≤ _
    rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub]
    linarith [coord_round_error q (z.re-o₁) hq,coord_round_error q (z.im-o₂) hq]
  · simp [clip,shiftedLabel,hz,shiftedValue,hq.le]
theorem shifted_quantized_witness {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (R V : Ω → ℂ)
    (B M o₁ o₂ q : ℝ) (hB : 0 ≤ B) (hR : ∀ x, ‖R x‖ ≤ B) (hM : 0 < M)
    (hq : 0 < q) (hq1 : q ≤ 1/2) (hV : energy w V ≤ 1) :
    let b (x : Ω) := shiftedFiniteLabel M o₁ o₂ q hq (V x)
    let Q (x : Ω) := shiftedValue o₁ o₂ q ((b x).map Subtype.val)
    (∀ x, ‖clip M (V x)-Q x‖ ≤ 2*q) ∧ energy w Q ≤ 4 ∧
      ‖corr w R V-corr w R Q‖ ≤ B/M+2*B*q := by
  dsimp only
  let W (x : Ω) := clip M (V x)
  let Q (x : Ω) := shiftedValue o₁ o₂ q ((shiftedFiniteLabel M o₁ o₂ q hq (V x)).map Subtype.val)
  have hqu (x : Ω) : ‖W x-Q x‖ ≤ 2*q := by
    unfold W Q
    rw [shiftedFiniteLabel_val]
    exact shifted_approximation M o₁ o₂ q hq (V x)
  refine ⟨hqu,?_,?_⟩
  · change energy w Q ≤ 4
    have hqW (x : Ω) : ‖Q x‖ ≤ ‖W x‖ + 1 := by
      have h := norm_add_le (W x) (Q x-W x)
      rw [show W x+(Q x-W x)=Q x by ring,norm_sub_rev] at h
      linarith [hqu x]
    have hpt (x : Ω) : ‖Q x‖^2 ≤ 2*‖V x‖^2+2 := by
      have he := (hqW x).trans (add_le_add_left (clip_norm_le M (V x)) 1)
      have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
      nlinarith [sq_nonneg (‖V x‖-1)]
    calc
      _ ≤ ∑ x, w x * (2*‖V x‖^2+2) := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hpt x) (hw x)
      _ = 2*energy w V + 2 := by
        unfold energy
        conv_rhs => rhs; rw [show (2 : ℝ) = (∑ x, w x) * 2 by rw [hw1,one_mul], Finset.sum_mul]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by linarith
  · change ‖corr w R V-corr w R Q‖ ≤ _
    have ha := norm_add_le (corr w R V-corr w R W) (corr w R W-corr w R Q)
    rw [show (corr w R V-corr w R W)+(corr w R W-corr w R Q) =
      corr w R V-corr w R Q by ring] at ha
    refine ha.trans (add_le_add (corr_clip_error w hw R V B M hB hR hM hV) ?_)
    refine (corr_error_le w hw R W Q).trans ?_
    calc
      _ ≤ ∑ x, w x * (2*B*q) := by
        apply Finset.sum_le_sum
        intro x _
        rw [mul_assoc,show 2*B*q = B*(2*q) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hR x) (hqu x) (norm_nonneg _) hB) (hw x)
      _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]
end Green17.CharacteristicQuantization
end
section
open scoped BigOperators
namespace Green17.CharacteristicRefinement
open FiniteFactorEnergy CharacteristicQuantization
open Classical
theorem shifted_quantized_refine_gain {X Y : Type*} [Fintype X] [Fintype Y]
    (w f : X → ℝ) (a : X → Y) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (V : X → ℂ) (δ M o₁ o₂ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 4/δ ≤ M)
    (hV : energy w V ≤ 1) (hcor : δ ≤ ‖finiteWeightedInner w (residual w f a) V‖) :
    let b (x : X) := shiftedFiniteLabel M o₁ o₂ (δ/8) (by positivity) (V x)
    factorEnergy w f a + δ^2/16 ≤ factorEnergy w f (fun x => (a x,b x)) := by
  have hq : 0 < δ/8 := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity : 0 < 4/δ) hM
  let b (x : X) := shiftedFiniteLabel M o₁ o₂ (δ/8) hq (V x)
  let Q (x : X) := shiftedValue o₁ o₂ (δ/8) ((b x).map Subtype.val)
  have hres := residual_unit_bound w f a hw hf0 hf1
  have hcval : ∀ U, corr w (residual w f a) U = finiteWeightedInner w (residual w f a) U := by
    intro U
    simp [corr,finiteWeightedInner,mul_assoc]
  obtain ⟨_,hpower,hcorr⟩ := shifted_quantized_witness w hw hw1 (residual w f a) V
    1 M o₁ o₂ (δ/8) (by norm_num) hres hM0 hq (by linarith) hV
  have hfrac : 1/M ≤ δ/4 := by
    apply (div_le_iff₀ hM0).mpr
    have H := (div_le_iff₀ hδ).mp hM
    linarith
  have herror : ‖finiteWeightedInner w (residual w f a) V -
      finiteWeightedInner w (residual w f a) Q‖ ≤ δ/2 := by
    rw [← hcval,← hcval]
    exact hcorr.trans (by linarith)
  have hQ : δ/2 ≤ ‖finiteWeightedInner w (residual w f a) Q‖ := by
    let A := finiteWeightedInner w (residual w f a) V
    let B := finiteWeightedInner w (residual w f a) Q
    have h := norm_add_le (A-B) B
    rw [sub_add_cancel] at h
    change δ ≤ ‖A‖ at hcor
    change ‖A-B‖ ≤ δ/2 at herror
    linarith only [h,hcor,herror]
  have hgain := refine_energy_gain w f a (fun x => (a x,b x)) Prod.fst (fun _ => rfl)
    hw (fun z => shiftedValue o₁ o₂ (δ/8) (z.2.map Subtype.val))
    (δ/2) 4 (by positivity) (by norm_num) hpower hQ
  simpa only [factorEnergy,show (δ/2)^2/4=δ^2/16 by ring] using hgain
end Green17.CharacteristicRefinement
end
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy CharacteristicQuantization
open Classical
structure TableLimit {ι Y : Type*} (l : Filter ι) {X : ι → Type*} [∀ i, Fintype (X i)]
    (w f : ∀ i, X i → ℝ) (a : ∀ i, X i → Y) where
  masses : Y → ℝ
  moments : Y → ℝ
  mass_tendsto : ∀ y, Tendsto (fun i => cellMass (w i) (a i) y) l (𝓝 (masses y))
  moment_tendsto : ∀ y, Tendsto (fun i => cellMoment (w i) (f i) (a i) y) l (𝓝 (moments y))
noncomputable def TableLimit.energy {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T : TableLimit l w f a) : ℝ :=
  ∑ y, (T.moments y)^2/(T.masses y)
theorem TableLimit.tendsto_energy {ι Y : Type*} [Fintype Y] {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T : TableLimit l w f a) (hw : ∀ i x, 0 ≤ w i x)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    Tendsto (fun i => factorEnergy (w i) (f i) (a i)) l (𝓝 T.energy) :=
  tendsto_factorEnergy_of_tables w f a hw hf0 hf1 T.masses T.moments T.mass_tendsto T.moment_tendsto
theorem TableLimit.energy_mem {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T : TableLimit l w f a) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    0 ≤ T.energy ∧ T.energy ≤ 1 := by
  have H := T.tendsto_energy hw hf0 hf1
  have h i := factorEnergy_mem (w i) (f i) (a i) (hw i) (hw1 i) (hf0 i) (hf1 i)
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds H (.of_forall fun i => (h i).1),
    le_of_tendsto_of_tendsto H tendsto_const_nhds (.of_forall fun i => (h i).2)⟩
theorem TableLimit.gain_of_eventual {ι Y Z : Type*} [Fintype Y] [Fintype Z]
    {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, Fintype (X i)]
    {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y} {b : ∀ i, X i → Z}
    (old : TableLimit l w f a) (new : TableLimit l w f b)
    (hw : ∀ i x, 0 ≤ w i x) (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) (c : ℝ)
    (h : ∀ᶠ i in l, factorEnergy (w i) (f i) (a i)+c ≤ factorEnergy (w i) (f i) (b i)) :
    old.energy+c ≤ new.energy := by
  exact le_of_tendsto_of_tendsto ((old.tendsto_energy hw hf0 hf1).add tendsto_const_nhds)
    (new.tendsto_energy hw hf0 hf1) h
theorem TableLimit.shifted_gain {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y} (old : TableLimit l w f a)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1)
    (V : ∀ i, X i → ℂ) (δ M o₁ o₂ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 4/δ ≤ M)
    (h : ∀ᶠ i in l, CharacteristicQuantization.energy (w i) (V i) ≤ 1 ∧
      δ ≤ ‖finiteWeightedInner (w i) (residual (w i) (f i) (a i)) (V i)‖)
    (new : TableLimit l w f (fun i x =>
      (a i x,shiftedFiniteLabel M o₁ o₂ (δ/8) (by positivity) (V i x)))) :
    old.energy+δ^2/16 ≤ new.energy := by
  apply TableLimit.gain_of_eventual old new hw hf0 hf1
  filter_upwards [h] with i hi
  exact shifted_quantized_refine_gain (w i) (f i) (a i) (hw i) (hw1 i) (hf0 i) (hf1 i)
    (V i) δ M o₁ o₂ hδ hδ1 hM hi.1 hi.2
theorem exists_unit_interval_ultralimit {ι : Type*} (U : Ultrafilter ι) (g : ι → ℝ)
    (h : ∀ᶠ i in (U : Filter ι), g i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, Tendsto g (U : Filter ι) (𝓝 t) := by
  obtain ⟨t,ht,hlim⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).ultrafilter_le_nhds'
    (U.map g) (Ultrafilter.mem_map.mpr h)
  rw [Ultrafilter.coe_map] at hlim
  exact ⟨t,ht,hlim⟩
theorem TableLimit.nonempty_of_ultrafilter {ι Y : Type*} (U : Ultrafilter ι)
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (w f : ∀ i, X i → ℝ) (a : ∀ i, X i → Y)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    Nonempty (TableLimit (U : Filter ι) w f a) := by
  have hp (i : ι) (y : Y) : cellMass (w i) (a i) y ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]
    · rw [← hw1 i]
      apply Finset.sum_le_sum
      intro x _
      split <;> simp [hw]
  have hm (i : ι) (y : Y) : cellMoment (w i) (f i) (a i) y ∈ Set.Icc (0 : ℝ) 1 :=
    let H := cellMoment_mem (w i) (f i) (a i) (hw i) (hf0 i) (hf1 i) y
    ⟨H.1,H.2.trans (hp i y).2⟩
  have EP (y : Y) := exists_unit_interval_ultralimit U (fun i => cellMass (w i) (a i) y)
    (.of_forall fun i => hp i y)
  have EM (y : Y) := exists_unit_interval_ultralimit U (fun i => cellMoment (w i) (f i) (a i) y)
    (.of_forall fun i => hm i y)
  choose p hp₀ hp_lim using EP
  choose m hm₀ hm_lim using EM
  exact ⟨⟨p,m,hp_lim,hm_lim⟩⟩
include invHyp in
theorem exists_eventual_ternary_characteristic_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ {ι Y : Type} {l : Filter ι} (n : ι → ℕ)
        (f : ∀ i, TWord (n i) → ℝ) (a : ∀ i, TWord (n i) → Y)
        (_hf0 : ∀ i x, 0 ≤ f i x) (_hf1 : ∀ i x, f i x ≤ 1),
        (∀ᶠ i in l, ∃ (g h : TWord (n i) → ℂ),
          (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, ‖h x‖ ≤ 1) ∧
          ε ≤ ‖tensorCorr ternaryBaseMass g (residual (tensorWordMass ternaryNoiseWeight) (f i) (a i)) h‖) →
        ∃ (P : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3)) (L : ∀ i, TWord (n i) → ℂ),
          (∀ᶠ i in l, (∀ j, (P i).val j 0 = 1) ∧
            (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (L i) k = 0) ∧
            CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
              (fun x => L i x * wordProductTest (P i).val x) ≤ 1 ∧
            δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight)
              (residual (tensorWordMass ternaryNoiseWeight) (f i) (a i))
              (fun x => L i x * wordProductTest (P i).val x)‖) := by
  obtain ⟨D,δ₀,hδ₀,H⟩ := ternary_global_inverse_product_correlation ε hε
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  refine ⟨D,δ,hδ,min_le_right _ _,?_⟩
  intro ι Y l n f a hf0 hf1 bad
  let W (i : ι) := UnitPhaseWord (Fin (n i)) (Fin 3) × (TWord (n i) → ℂ)
  let Good (i : ι) (p : W i) :=
    (∀ j, p.1.val j 0 = 1) ∧
    (∀ k, D < ternaryWordDegree k → complexTernaryCoeff p.2 k = 0) ∧
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (fun x => p.2 x * wordProductTest p.1.val x) ≤ 1 ∧
    δ ≤ ‖finiteWeightedInner (tensorWordMass ternaryNoiseWeight)
      (residual (tensorWordMass ternaryNoiseWeight) (f i) (a i))
      (fun x => p.2 x * wordProductTest p.1.val x)‖
  have hev : ∀ᶠ i in l, ∃ p : W i, Good i p := by
    filter_upwards [bad] with i hi
    obtain ⟨g,h,hg,hh,hfail⟩ := hi
    let w := tensorWordMass (n := n i) ternaryNoiseWeight
    obtain ⟨hw,_⟩ := ternaryWordMass_mem (n i)
    obtain ⟨P,L,hP,hL,hLE,hcor⟩ := H (n i) (residual w (f i) (a i)) g h
      (residual_unit_bound w (f i) (a i) hw (hf0 i) (hf1 i)) hg hh hfail
    refine ⟨(P,L),hP,hL,?_,(min_le_left _ _).trans hcor⟩
    have hphase (x : TWord (n i)) : ‖wordProductTest P.val x‖ = 1 := by
      simp [wordProductTest,norm_prod,P.property]
    simpa [CharacteristicQuantization.energy,Complex.norm_mul,hphase] using hLE
  let p (i : ι) : W i := if hi : ∃ p : W i, Good i p then Classical.choose hi
    else (⟨fun _ _ => 1,fun _ _ => norm_one⟩,fun _ => 0)
  have hp : ∀ᶠ i in l, Good i (p i) := by
    filter_upwards [hev] with i hi
    dsimp [p]
    rw [dif_pos hi]
    exact Classical.choose_spec hi
  exact ⟨fun i => (p i).1,fun i => (p i).2,hp⟩
end Green17.CharacteristicRefinement
end
section
namespace Green17.AtomFreeGrid
open Set MeasureTheory
open scoped ENNReal
theorem countable_atoms (μ : Measure ℝ) [SFinite μ] :
    Set.Countable {x : ℝ | 0 < μ {x}} :=
  Measure.countable_meas_pos_of_disjoint_iUnion
    (As := fun x : ℝ => {x}) (fun _ => measurableSet_singleton _)
    (fun _ _ h => Set.disjoint_singleton.mpr h)
theorem exists_offset_avoiding (q : ℝ) (hq : 0 < q) (A : Set ℝ) (hA : A.Countable) :
    ∃ o ∈ Ioo (0 : ℝ) q, ∀ k : ℤ, o + (k : ℝ)*q ∉ A := by
  let bad := (fun x : ℝ × ℤ => x.1-(x.2 : ℝ)*q) '' (A ×ˢ (univ : Set ℤ))
  have hb : bad.Countable := (hA.prod (Set.to_countable _)).image _
  have hn : ¬ Ioo (0 : ℝ) q ⊆ bad := by
    intro hsub
    have hzero : volume (Ioo (0 : ℝ) q) = 0 :=
      (hb.mono hsub).measure_zero _
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_eq_zero] at hzero
    exact (not_le_of_gt hq) hzero
  obtain ⟨o,ho,hn⟩ := Set.not_subset.mp hn
  refine ⟨o,ho,fun k hk => hn ?_⟩
  exact ⟨(o+(k : ℝ)*q,k),⟨hk,Set.mem_univ _⟩,by simp⟩
theorem exists_atom_free_offset {L : Type*} [Countable L]
    (μ : L → Measure ℝ) [∀ l, SFinite (μ l)]
    (q : ℝ) (hq : 0 < q) :
    ∃ o ∈ Ioo (0 : ℝ) q, ∀ (l : L) (k : ℤ), μ l {o+(k : ℝ)*q} = 0 := by
  let A := ⋃ l, {x : ℝ | 0 < μ l {x}}
  have hA : A.Countable := Set.countable_iUnion (fun l => countable_atoms (μ l))
  obtain ⟨o,ho,hgood⟩ := exists_offset_avoiding q hq A hA
  refine ⟨o,ho,fun l k => ?_⟩
  by_contra hn
  exact hgood k (Set.mem_iUnion.mpr ⟨l,pos_iff_ne_zero.mpr hn⟩)
theorem exists_atom_free_threshold {L : Type*} [Countable L]
    (μ : L → Measure ℝ) [∀ l, SFinite (μ l)]
    (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ l : L, μ l {t} = 0 := by
  let A := ⋃ l, {x : ℝ | 0 < μ l {x}}
  have hA : A.Countable := Set.countable_iUnion (fun l => countable_atoms (μ l))
  have hn : ¬ Ioo a b ⊆ A := by
    intro hsub
    have hzero : volume (Ioo a b) = 0 := (hA.mono hsub).measure_zero _
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hzero
    linarith
  obtain ⟨t,ht,htA⟩ := Set.not_subset.mp hn
  refine ⟨t,ht,fun l => ?_⟩
  by_contra h
  exact htA (Set.mem_iUnion.mpr ⟨l,pos_iff_ne_zero.mpr h⟩)
end Green17.AtomFreeGrid
end
section
namespace Green17.AtomFreeGrid
open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
def axisCell (o q : ℝ) (k : ℤ) : Set ℝ :=
  Ico (o+(k : ℝ)*q) (o+((k : ℝ)+1)*q)
def clippedComplexCell (M o₁ o₂ q : ℝ) (j : Option (ℤ × ℤ)) : Set ℂ :=
  match j with
  | none => (fun z : ℂ => ‖z‖) ⁻¹' Ioi M
  | some (k,l) => ((fun z : ℂ => ‖z‖) ⁻¹' Iic M) ∩
      (Complex.re ⁻¹' axisCell o₁ q k ∩ Complex.im ⁻¹' axisCell o₂ q l)
theorem null_frontier_inter (μ : Measure Ω) {s t : Set Ω}
    (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) :
    μ (frontier (s∩t)) = 0 :=
  measure_mono_null (frontier_inter_subset s t) (measure_union_null
    (measure_mono_null inter_subset_left hs) (measure_mono_null inter_subset_right ht))
theorem null_frontier_axis {g : Ω → ℝ} (hg : Continuous g) (μ : Measure Ω)
    (o q : ℝ) (hq : 0 < q) (k : ℤ)
    (h : ∀ k : ℤ, μ (g ⁻¹' {o+(k : ℝ)*q}) = 0) :
    μ (frontier (g ⁻¹' axisCell o q k)) = 0 := by
  apply measure_mono_null (hg.frontier_preimage_subset _)
  rw [axisCell,frontier_Ico (by linarith : o+(k : ℝ)*q < o+((k : ℝ)+1)*q)]
  change μ (g ⁻¹' ({o+(k : ℝ)*q} ∪ {o+((k : ℝ)+1)*q})) = 0
  rw [preimage_union]
  exact measure_union_null (h k) (by simpa only [Int.cast_add,Int.cast_one] using h (k+1))
theorem clippedComplexCell_null_frontier {g : Ω → ℂ} (hg : Continuous g) (μ : Measure Ω)
    (M o₁ o₂ q : ℝ) (hq : 0 < q)
    (hn : μ ((fun x => ‖g x‖) ⁻¹' {M}) = 0)
    (hr : ∀ k : ℤ, μ ((Complex.re ∘ g) ⁻¹' {o₁+(k : ℝ)*q}) = 0)
    (hi : ∀ k : ℤ, μ ((Complex.im ∘ g) ⁻¹' {o₂+(k : ℝ)*q}) = 0)
    (j : Option (ℤ × ℤ)) :
    μ (frontier (g ⁻¹' clippedComplexCell M o₁ o₂ q j)) = 0 := by
  have hnorm : μ (frontier ((fun x => ‖g x‖) ⁻¹' Iic M)) = 0 :=
    measure_mono_null ((hg.norm.frontier_preimage_subset _).trans
      (preimage_mono (frontier_Iic_subset _))) hn
  cases j with
  | none =>
    change μ (frontier ((fun x => ‖g x‖) ⁻¹' Ioi M)) = 0
    rw [← compl_Iic,preimage_compl,frontier_compl]
    exact hnorm
  | some kl =>
    rcases kl with ⟨k,l⟩
    exact null_frontier_inter μ hnorm (null_frontier_inter μ
      (null_frontier_axis (Complex.continuous_re.comp hg) μ o₁ q hq k hr)
      (null_frontier_axis (Complex.continuous_im.comp hg) μ o₂ q hq l hi))
theorem null_frontier_finset_inter {K : Type*} (μ : Measure Ω)
    (s : Finset K) (F : K → Set Ω)
    (h : ∀ k ∈ s, μ (frontier (F k)) = 0) :
    μ (frontier (⋂ k ∈ s, F k)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.set_biInter_insert]
    exact null_frontier_inter μ (h k (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem axisCell_mem_iff {o q x : ℝ} (hq : 0 < q) (k : ℤ) :
    x ∈ axisCell o q k ↔ ⌊(x-o)/q⌋ = k := by
  rw [Int.floor_eq_iff,le_div_iff₀ hq,div_lt_iff₀ hq]
  change (_ ≤ x ∧ x < _) ↔ _
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
theorem clippedComplexCell_eq_fiber (M o₁ o₂ q : ℝ) (hq : 0 < q) (j : Option (ℤ × ℤ)) :
    clippedComplexCell M o₁ o₂ q j = {z |
      CharacteristicQuantization.shiftedLabel M o₁ o₂ q z = j} := by
  ext z
  cases j with
  | none =>
    by_cases hz : ‖z‖ ≤ M <;> simp [clippedComplexCell,CharacteristicQuantization.shiftedLabel,hz,
      not_lt_of_ge]
  | some kl =>
    rcases kl with ⟨k,l⟩
    by_cases hz : ‖z‖ ≤ M <;>
      simp [clippedComplexCell,CharacteristicQuantization.shiftedLabel,CharacteristicQuantization.shiftedBin,
        hz,axisCell_mem_iff hq,Prod.ext_iff]
theorem exists_clipped_grid_parameters [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {g : Ω → ℂ} (hg : Continuous g) (M₀ M₁ q : ℝ) (hM : M₀ < M₁) (hq : 0 < q) :
    ∃ M ∈ Ioo M₀ M₁, ∃ o₁ ∈ Ioo (0 : ℝ) q, ∃ o₂ ∈ Ioo (0 : ℝ) q,
      (μ : Measure Ω) ((fun x => ‖g x‖) ⁻¹' {M}) = 0 ∧
      (∀ j : ℤ, (μ : Measure Ω) ((Complex.re ∘ g) ⁻¹' {o₁+(j : ℝ)*q}) = 0) ∧
      (∀ j : ℤ, (μ : Measure Ω) ((Complex.im ∘ g) ⁻¹' {o₂+(j : ℝ)*q}) = 0) := by
  let m : Measure Ω := μ
  let ν₀ : Measure ℝ := m.map (fun x => ‖g x‖)
  let ν₁ : Measure ℝ := m.map (Complex.re ∘ g)
  let ν₂ : Measure ℝ := m.map (Complex.im ∘ g)
  have : IsFiniteMeasure ν₀ := by dsimp [ν₀]; infer_instance
  have : IsFiniteMeasure ν₁ := by dsimp [ν₁]; infer_instance
  have : IsFiniteMeasure ν₂ := by dsimp [ν₂]; infer_instance
  obtain ⟨M,hM',hn⟩ := exists_atom_free_threshold (fun _ : Unit => ν₀) M₀ M₁ hM
  obtain ⟨o₁,ho₁,hr⟩ := exists_atom_free_offset (fun _ : Unit => ν₁) q hq
  obtain ⟨o₂,ho₂,hi⟩ := exists_atom_free_offset (fun _ : Unit => ν₂) q hq
  refine ⟨M,hM',o₁,ho₁,o₂,ho₂,?_,?_,?_⟩
  · have H := hn ()
    rw [show ν₀ = m.map (fun x => ‖g x‖) from rfl,
      Measure.map_apply hg.norm.measurable (measurableSet_singleton _)] at H
    exact H
  · intro j
    have H := hr () j
    rw [show ν₁ = m.map (Complex.re ∘ g) from rfl,
      Measure.map_apply (Complex.continuous_re.comp hg).measurable (measurableSet_singleton _)] at H
    exact H
  · intro j
    have H := hi () j
    rw [show ν₂ = m.map (Complex.im ∘ g) from rfl,
      Measure.map_apply (Complex.continuous_im.comp hg).measurable (measurableSet_singleton _)] at H
    exact H
end Green17.AtomFreeGrid
end
section
open scoped Topology ENNReal BigOperators
namespace Green17.AtomFreeGrid
open Filter Set MeasureTheory
open CharacteristicQuantization CharacteristicRefinement FiniteFactorEnergy
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
theorem cellMoment_eq_marked_cellMass {X Y : Type*} [Fintype X]
    (w : X → ℝ) (a : X → Y) (b : X → Bool) (y : Y) :
    cellMoment w (fun x => if b x then 1 else 0) a y =
      cellMass w (fun x => (a x,b x)) (y,true) := by
  classical
  unfold cellMoment cellMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : a x = y <;> cases hb : b x <;> simp [h,hb]
end Green17.AtomFreeGrid
end
section
open scoped BigOperators ENNReal Topology
namespace Green17.CharacteristicRefinement
open Filter Set MeasureTheory FiniteFactorEnergy CharacteristicQuantization AtomFreeGrid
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
theorem exists_marked_witness_law {ι Y : Type*} [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (U : Ultrafilter ι) {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (a : ∀ i, X i → Y) (mark : ∀ i, X i → Bool) (V : ∀ i, X i → ℂ)
    (hV : ∀ i, CharacteristicQuantization.energy (w i) (V i) ≤ 1) :
    ∃ μ : ProbabilityMeasure (Y × Bool × ℂ),
      Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
        (fun x => (a i x,mark i x,V i x))) (U : Filter ι) (𝓝 μ) := by
  let Z := Y × Bool × ℂ
  let F (i : ι) (x : X i) : Z := (a i x,mark i x,V i x)
  let P (i : ι) := empiricalProbability (w i) (hw i) (hw1 i) (F i)
  have H : IsTightMeasureSet {x : Measure Z | ∃ μ ∈ Set.range P, (μ : Measure Z) = x} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅,isCompact_empty,fun μ _ => htop ▸ le_top⟩
    have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
    let R := Real.sqrt (1/ε.toReal)
    have hR : 0 < R := Real.sqrt_pos_of_pos (by positivity)
    have hR2 : R^2 = 1/ε.toReal := Real.sq_sqrt (by positivity)
    let K : Set Z := (Set.univ : Set Y) ×ˢ ((Set.univ : Set Bool) ×ˢ Metric.closedBall (0 : ℂ) R)
    have hK : IsCompact K := isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall _ _))
    refine ⟨K,hK,?_⟩
    rintro μ ⟨μ',⟨i,rfl⟩,rfl⟩
    rw [empiricalProbability_apply _ _ _ _ hK.isClosed.measurableSet.compl,← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ x, (w i x * ‖V i x‖^2)/(R^2) := by
        apply Finset.sum_le_sum
        intro x _
        have hmem : F i x ∈ K ↔ ‖V i x‖ ≤ R := by
          change (a i x,(mark i x,V i x)) ∈
            (Set.univ : Set Y) ×ˢ ((Set.univ : Set Bool) ×ˢ Metric.closedBall (0 : ℂ) R) ↔ _
          rw [Set.mem_prod,Set.mem_prod]
          simp only [Set.mem_univ,true_and,Metric.mem_closedBall,dist_zero_right]
        by_cases hx : R < ‖V i x‖
        · have hx' : F i x ∈ Kᶜ := by rw [Set.mem_compl_iff,hmem]; exact not_le.mpr hx
          rw [if_pos hx',le_div_iff₀ (sq_pos_of_pos hR)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx.le 2) (hw i x)
        · have hx' : F i x ∉ Kᶜ := by rw [Set.mem_compl_iff,not_not,hmem]; exact le_of_not_gt hx
          rw [if_neg hx']
          exact div_nonneg (mul_nonneg (hw i x) (sq_nonneg _)) (sq_nonneg _)
      _ = CharacteristicQuantization.energy (w i) (V i)/(R^2) := by
        rw [CharacteristicQuantization.energy, Finset.sum_div]
      _ ≤ 1/(R^2) := div_le_div_of_nonneg_right (hV i) (sq_nonneg _)
      _ = ε.toReal := by rw [hR2,one_div,one_div,inv_inv]
  have hcompact : IsCompact (closure (Set.range P)) := isCompact_closure_of_isTightMeasureSet H
  obtain ⟨μ,_,hμ⟩ := hcompact.ultrafilter_le_nhds' (U.map P) (Ultrafilter.mem_map.mpr
    (Filter.Eventually.of_forall (fun i => subset_closure (Set.mem_range_self i))))
  rw [Ultrafilter.coe_map] at hμ
  exact ⟨μ,hμ⟩
theorem exists_eventual_marked_witness_law {ι Y : Type*} [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (U : Ultrafilter ι) {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (a : ∀ i, X i → Y) (mark : ∀ i, X i → Bool) (V : ∀ i, X i → ℂ)
    (hV : ∀ᶠ i in (U : Filter ι), CharacteristicQuantization.energy (w i) (V i) ≤ 1) :
    ∃ μ : ProbabilityMeasure (Y × Bool × ℂ),
      Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
        (fun x => (a i x,mark i x,V i x))) (U : Filter ι) (𝓝 μ) := by
  let W (i : ι) (x : X i) := if CharacteristicQuantization.energy (w i) (V i) ≤ 1 then V i x else 0
  have hW (i : ι) : CharacteristicQuantization.energy (w i) (W i) ≤ 1 := by
    by_cases h : CharacteristicQuantization.energy (w i) (V i) ≤ 1
    · simp [W,h]
    · have hWzero : W i = fun _ => 0 := by funext x; simp [W,h]
      rw [hWzero]
      simp [CharacteristicQuantization.energy]
  obtain ⟨μ,hμ⟩ := exists_marked_witness_law U w hw hw1 a mark W hW
  refine ⟨μ,hμ.congr' ?_⟩
  filter_upwards [hV] with i hi
  simp [W,hi]
end Green17.CharacteristicRefinement
end
section
open scoped BigOperators ENNReal Topology
namespace Green17.CharacteristicRefinement
open Filter Set MeasureTheory FiniteFactorEnergy CharacteristicQuantization AtomFreeGrid
open Classical
theorem clippedComplexCell_measurable (M o₁ o₂ q : ℝ) (j : Option (ℤ × ℤ)) :
    MeasurableSet (clippedComplexCell M o₁ o₂ q j) := by
  cases j with
  | none => exact measurableSet_Ioi.preimage continuous_norm.measurable
  | some kl =>
    rcases kl with ⟨k,l⟩
    exact (measurableSet_Iic.preimage continuous_norm.measurable).inter
      ((measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
        (measurableSet_Ico.preimage Complex.continuous_im.measurable))
theorem shiftedFiniteLabel_fiber {M o₁ o₂ q : ℝ} (hq : 0 < q)
    (j : Option ↥(shiftedBins M o₁ o₂ q)) :
    {z | shiftedFiniteLabel M o₁ o₂ q hq z = j} =
      clippedComplexCell M o₁ o₂ q (j.map Subtype.val) := by
  ext z
  rw [clippedComplexCell_eq_fiber _ _ _ _ hq]
  change shiftedFiniteLabel M o₁ o₂ q hq z = j ↔ shiftedLabel M o₁ o₂ q z = _
  rw [← shiftedFiniteLabel_val _ _ _ _ hq]
  exact (Option.map_injective Subtype.val_injective).eq_iff.symm
noncomputable def tableLimit_of_marked_empirical {ι Z B : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [HasOuterApproxClosed Z]
    {l : Filter ι} {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (F : ∀ i, X i → Z) (A : Z → B) (mark : Z → Bool) (hmark : Continuous mark)
    (μ : ProbabilityMeasure Z)
    (hμ : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (F i)) l (𝓝 μ))
    (hB : ∀ b, MeasurableSet {z | A z = b})
    (hb : ∀ b, (μ : Measure Z) (frontier {z | A z = b}) = 0) :
    TableLimit l w (fun i x => if mark (F i x) then 1 else 0) (fun i x => A (F i x)) where
  masses b := ((μ : Measure Z) {z | A z = b}).toReal
  moments b := ((μ : Measure Z) ({z | A z = b} ∩ {z | mark z = true})).toReal
  mass_tendsto b := by
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ (hb b)
    have HT := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Z) _)).comp H
    have he (i : ι) : ((empiricalProbability (w i) (hw i) (hw1 i) (F i) : Measure Z)
        {z | A z = b}).toReal = cellMass (w i) (fun x => A (F i x)) b :=
      empiricalProbability_toReal _ _ _ _ (hB b)
    exact HT.congr' (.of_forall he)
  moment_tendsto b := by
    have hmc : IsClopen {z | mark z = true} := by
      exact (isClopen_discrete ({true} : Set Bool)).preimage hmark
    have Hmark : (μ : Measure Z) (frontier {z | mark z = true}) = 0 := by
      rw [hmc.frontier_eq,measure_empty]
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
      (null_frontier_inter (μ : Measure Z) (hb b) Hmark)
    have HT := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Z) _)).comp H
    have he (i : ι) : ((empiricalProbability (w i) (hw i) (hw1 i) (F i) : Measure Z)
        ({z | A z = b} ∩ {z | mark z = true})).toReal =
        cellMoment (w i) (fun x => if mark (F i x) then 1 else 0) (fun x => A (F i x)) b := by
      rw [empiricalProbability_toReal _ _ _ _ ((hB b).inter hmc.isClosed.measurableSet),
        cellMoment_eq_marked_cellMass]
      unfold cellMass
      apply Finset.sum_congr rfl
      intro x _
      by_cases h₁ : A (F i x) = b <;> cases h₂ : mark (F i x) <;> simp [h₁,h₂]
    exact HT.congr' (.of_forall he)
theorem empiricalProbability_map {X Z T : Type*} [Fintype X] [MeasurableSpace Z]
    [MeasurableSpace T] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (V : X → Z) (g : Z → T) (hg : Measurable g) :
    (empiricalProbability w hw hw1 V).map hg.aemeasurable = empiricalProbability w hw hw1 (g ∘ V) := by
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  change (Measure.map g (empiricalProbability w hw hw1 V : Measure Z)) s =
    (empiricalProbability w hw hw1 (g ∘ V) : Measure T) s
  rw [Measure.map_apply hg hs]
  exact (empiricalProbability_apply w hw hw1 V (hg hs)).trans
    (empiricalProbability_apply w hw hw1 (g ∘ V) hs).symm
structure WitnessGridBoundary (μ : Measure ℂ) (M o₁ o₂ q : ℝ) : Prop where
  norm_null : μ ((fun z : ℂ => ‖z‖) ⁻¹' {M}) = 0
  re_null : ∀ j : ℤ, μ (Complex.re ⁻¹' {o₁+(j : ℝ)*q}) = 0
  im_null : ∀ j : ℤ, μ (Complex.im ⁻¹' {o₂+(j : ℝ)*q}) = 0
def WitnessGridLimit {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (V : ∀ i, X i → ℂ) (M o₁ o₂ q : ℝ) : Prop :=
  ∃ ζ : ProbabilityMeasure ℂ,
    Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (V i)) l (𝓝 ζ) ∧
    WitnessGridBoundary (ζ : Measure ℂ) M o₁ o₂ q
theorem exists_compatible_shifted_tables {ι Y : Type*} [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (a : ∀ i, X i → Y) (mark : ∀ i, X i → Bool) (V : ∀ i, X i → ℂ)
    (μ : ProbabilityMeasure (Y × Bool × ℂ))
    (hμ : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
      (fun x => (a i x,mark i x,V i x))) l (𝓝 μ))
    (M₀ M₁ q : ℝ) (hM : M₀ < M₁) (hq : 0 < q) :
    ∃ M ∈ Ioo M₀ M₁, ∃ o₁ ∈ Ioo (0 : ℝ) q, ∃ o₂ ∈ Ioo (0 : ℝ) q,
      WitnessGridLimit (l := l) w hw hw1 V M o₁ o₂ q ∧
      Nonempty (TableLimit l w (fun i x => if mark i x then 1 else 0) a) ∧
      Nonempty (TableLimit l w (fun i x => if mark i x then 1 else 0)
        (fun i x => (a i x,shiftedFiniteLabel M o₁ o₂ q hq (V i x)))) := by
  let Z := Y × Bool × ℂ
  let F (i : ι) (x : X i) : Z := (a i x,mark i x,V i x)
  let Aold (z : Z) : Y := z.1
  let Bmark (z : Z) : Bool := z.2.1
  let G (z : Z) : ℂ := z.2.2
  have hg : Continuous G := continuous_snd.comp continuous_snd
  have hm : Continuous Bmark := continuous_fst.comp continuous_snd
  have ha : Continuous Aold := continuous_fst
  obtain ⟨M,hM',o₁,ho₁,o₂,ho₂,hn,hr,hi⟩ :=
    exists_clipped_grid_parameters μ hg M₀ M₁ q hM hq
  have hOld (y : Y) : IsClopen {z | Aold z = y} :=
    (isClopen_discrete ({y} : Set Y)).preimage ha
  have hNull (y : Y) : (μ : Measure Z) (frontier {z | Aold z = y}) = 0 := by
    rw [(hOld y).frontier_eq,measure_empty]
  let Anew (z : Z) := (Aold z,shiftedFiniteLabel M o₁ o₂ q hq (G z))
  have hEq (y : Y × Option ↥(shiftedBins M o₁ o₂ q)) :
      {z | Anew z = y} = {z | Aold z = y.1} ∩ G ⁻¹' clippedComplexCell M o₁ o₂ q (y.2.map Subtype.val) := by
    rw [← shiftedFiniteLabel_fiber hq]
    ext z
    simp only [Anew,mem_ofPred_eq,mem_inter_iff,mem_preimage]
    exact Prod.ext_iff
  refine ⟨M,hM',o₁,ho₁,o₂,ho₂,?_,?_,?_⟩
  · refine ⟨μ.map hg.measurable.aemeasurable,?_,?_⟩
    · have H := (ProbabilityMeasure.continuous_map hg).tendsto μ |>.comp hμ
      refine H.congr' (.of_forall fun i => ?_)
      exact empiricalProbability_map _ _ _ (F i) G hg.measurable
    · constructor
      · rw [ProbabilityMeasure.toMeasure_map μ,Measure.map_apply hg.measurable
          (continuous_norm.measurable (measurableSet_singleton _))]
        exact hn
      · intro j
        rw [ProbabilityMeasure.toMeasure_map μ,Measure.map_apply hg.measurable
          (Complex.continuous_re.measurable (measurableSet_singleton _))]
        exact hr j
      · intro j
        rw [ProbabilityMeasure.toMeasure_map μ,Measure.map_apply hg.measurable
          (Complex.continuous_im.measurable (measurableSet_singleton _))]
        exact hi j
  · exact ⟨tableLimit_of_marked_empirical w hw hw1 F Aold Bmark hm μ hμ
      (fun y => (hOld y).isClosed.measurableSet) hNull⟩
  · refine ⟨tableLimit_of_marked_empirical w hw hw1 F Anew Bmark hm μ hμ ?_ ?_⟩
    · intro y
      rw [hEq]
      exact (hOld y.1).isClosed.measurableSet.inter
        ((clippedComplexCell_measurable _ _ _ _ _).preimage hg.measurable)
    · intro y
      rw [hEq]
      exact null_frontier_inter (μ : Measure Z) (hNull y.1)
        (clippedComplexCell_null_frontier hg (μ : Measure Z) _ _ _ _ hq hn hr hi (y.2.map Subtype.val))
end Green17.CharacteristicRefinement
end
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy CharacteristicQuantization MeasureTheory
open Classical
inductive LimitCharacteristicPartition {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (D : ℕ) (q : ℝ) : ℕ → Type
  | start : LimitCharacteristicPartition U n D q 0
  | extend {r : ℕ} (old : LimitCharacteristicPartition U n D q r)
      (P : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3))
      (L : ∀ i, TWord (n i) → ℂ) (M o₁ o₂ : ℝ)
      (bounds : ∀ᶠ i in (U : Filter ι), (∀ j, (P i).val j 0 = 1) ∧
        (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (L i) k = 0) ∧
        CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
          (fun x => L i x * wordProductTest (P i).val x) ≤ 1) :
      LimitCharacteristicPartition U n D q (r+1)
noncomputable def LimitCharacteristicPartition.Label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartition U n D q r) : Type :=
  match A with
  | .start => Unit
  | .extend old _ _ M o₁ o₂ _ => old.Label × Option ↥(shiftedBins M o₁ o₂ q)
noncomputable instance LimitCharacteristicPartition.labelFintype {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartition U n D q r) :
    Fintype A.Label := by
  induction A with
  | start => exact inferInstanceAs (Fintype Unit)
  | extend old P L M o₁ o₂ h ih =>
    exact @instFintypeProd _ _ ih (inferInstanceAs (Fintype (Option ↥(shiftedBins M o₁ o₂ q))))
noncomputable def LimitCharacteristicPartition.label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartition U n D q r) (hq : 0 < q)
    (i : ι) (x : TWord (n i)) : A.Label :=
  match A with
  | .start => ()
  | .extend old P L M o₁ o₂ _ =>
    (old.label hq i x,shiftedFiniteLabel M o₁ o₂ q hq (L i x * wordProductTest (P i).val x))
theorem TableLimit.energy_unique {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {X : ι → Type*} [∀ i, Fintype (X i)] {w f : ∀ i, X i → ℝ} {a : ∀ i, X i → Y}
    (T T' : TableLimit l w f a) (hw : ∀ i x, 0 ≤ w i x)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1) :
    T.energy = T'.energy :=
  tendsto_nhds_unique (T.tendsto_energy hw hf0 hf1) (T'.tendsto_energy hw hf0 hf1)
end Green17.CharacteristicRefinement
end
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy CharacteristicQuantization MeasureTheory
open Classical
inductive LimitCharacteristicPartitionOver {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (Y : Type) (D : ℕ) (q : ℝ) : ℕ → Type
  | start : LimitCharacteristicPartitionOver U n Y D q 0
  | extend {r : ℕ} (old : LimitCharacteristicPartitionOver U n Y D q r)
      (P : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3))
      (L : ∀ i, TWord (n i) → ℂ) (M o₁ o₂ : ℝ)
      (bounds : ∀ᶠ i in (U : Filter ι), (∀ j, (P i).val j 0 = 1) ∧
        (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (L i) k = 0) ∧
        CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
          (fun x => L i x * wordProductTest (P i).val x) ≤ 1)
      (grid : WitnessGridLimit (l := (U : Filter ι))
        (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
        (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
        (fun i x => L i x * wordProductTest (P i).val x) M o₁ o₂ q) :
      LimitCharacteristicPartitionOver U n Y D q (r+1)
noncomputable def LimitCharacteristicPartitionOver.Label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r) : Type :=
  match A with
  | .start => Y
  | .extend old _ _ M o₁ o₂ _ _ => old.Label × Option ↥(shiftedBins M o₁ o₂ q)
noncomputable instance LimitCharacteristicPartitionOver.labelFintype {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} [Fintype Y] (A : LimitCharacteristicPartitionOver U n Y D q r) :
    Fintype A.Label := by
  induction A with
  | start => exact inferInstanceAs (Fintype Y)
  | extend old P L M o₁ o₂ h hgrid ih =>
    exact @instFintypeProd _ _ ih (inferInstanceAs (Fintype (Option ↥(shiftedBins M o₁ o₂ q))))
noncomputable def LimitCharacteristicPartitionOver.label {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (base : ∀ i, TWord (n i) → Y) (i : ι) (x : TWord (n i)) : A.Label :=
  match A with
  | .start => base i x
  | .extend old P L M o₁ o₂ _ _ =>
    (old.label hq base i x,shiftedFiniteLabel M o₁ o₂ q hq (L i x * wordProductTest (P i).val x))
noncomputable def LimitCharacteristicPartitionOver.forget {ι : Type} {U : Ultrafilter ι}
    {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ} (A : LimitCharacteristicPartitionOver U n Y D q r) :
    A.Label → Y :=
  match A with
  | .start => id
  | .extend old _ _ _ _ _ _ _ => fun y => old.forget y.1
include invHyp in
theorem exists_limit_characteristic_partition_over (ε : ℝ) (hε : 0 < ε) :
    ∃ (N D : ℕ) (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧
      ∀ {ι Y : Type} [Fintype Y] (U : Ultrafilter ι) (n : ι → ℕ)
        (mark : ∀ i, TWord (n i) → Bool) (base : ∀ i, TWord (n i) → Y),
      ∃ (r : ℕ) (_ : r ≤ N) (A : LimitCharacteristicPartitionOver U n Y D (δ/8) r),
        ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
          (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
          ‖tensorCorr ternaryBaseMass g
            (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
              (A.label (by positivity) base i)) h‖ < ε := by
  obtain ⟨D,δ,hδ,hδ1,inverse⟩ := exists_eventual_ternary_characteristic_witness ε hε
  let c := δ^2/16
  have hc : 0 < c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  have hN' : 1 < (N : ℝ)*c := (div_lt_iff₀ hc).mp hN
  refine ⟨N,D,δ,hδ,hδ1,?_⟩
  intro ι Y inst U n mark base
  have hq : 0 < δ/8 := by positivity
  let w (i : ι) := tensorWordMass (n := n i) ternaryNoiseWeight
  let f (i : ι) (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  have hw (i : ι) := (ternaryWordMass_mem (n i)).1
  have hw1 (i : ι) := (ternaryWordMass_mem (n i)).2
  have hf0 (i : ι) (x : TWord (n i)) : 0 ≤ f i x := by unfold f; split <;> norm_num
  have hf1 (i : ι) (x : TWord (n i)) : f i x ≤ 1 := by unfold f; split <;> norm_num
  let S (r : ℕ) := LimitCharacteristicPartitionOver U n Y D (δ/8) r
  let T (r : ℕ) (A : S r) : TableLimit (U : Filter ι) w f (A.label hq base) :=
    Classical.choice (TableLimit.nonempty_of_ultrafilter U w f _ hw hw1 hf0 hf1)
  let E (r : ℕ) (A : S r) := (T r A).energy
  let Good (r : ℕ) (A : S r) :=
    ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
      (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g (residual (w i) (f i) (A.label hq base i)) h‖ < ε
  have next (r : ℕ) (A : S r) (hbad : ¬Good r A) :
      ∃ B : S (r+1), E r A+c ≤ E (r+1) B := by
    have hbad' : ∀ᶠ i in (U : Filter ι), ∃ g h : TWord (n i) → ℂ,
        (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, ‖h x‖ ≤ 1) ∧
        ε ≤ ‖tensorCorr ternaryBaseMass g (residual (w i) (f i) (A.label hq base i)) h‖ := by
      have H := Ultrafilter.eventually_not.mpr hbad
      filter_upwards [H] with i hi
      push Not at hi
      obtain ⟨g,h,hg,hh,hh'⟩ := hi
      exact ⟨g,h,hg,hh,hh'⟩
    obtain ⟨P,L,hPL⟩ := inverse n f (A.label hq base) hf0 hf1 hbad'
    let V (i : ι) (x : TWord (n i)) := L i x * wordProductTest (P i).val x
    let Z := A.Label
    let : TopologicalSpace Z := ⊥
    have : DiscreteTopology Z := ⟨rfl⟩
    let : MeasurableSpace Z := borel Z
    have : BorelSpace Z := ⟨rfl⟩
    have hevPow := hPL.mono (fun _ h => h.2.2.1)
    obtain ⟨μ,hμ⟩ := exists_eventual_marked_witness_law U w hw hw1 (A.label hq base) mark V hevPow
    have hMs : 4/δ < 8/δ := div_lt_div_of_pos_right (by norm_num) hδ
    obtain ⟨M,hM,o₁,_,o₂,_,certificate,⟨old⟩,⟨new⟩⟩ :=
      exists_compatible_shifted_tables w hw hw1 (A.label hq base) mark V μ hμ (4/δ) (8/δ) (δ/8) hMs hq
    let B : S (r+1) := .extend A P L M o₁ o₂ (hPL.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)) certificate
    refine ⟨B,?_⟩
    have hG := old.shifted_gain hw hw1 hf0 hf1 V δ M o₁ o₂ hδ hδ1 hM.1.le
      (hPL.mono (fun _ h => h.2.2)) new
    have hO : E r A = old.energy := TableLimit.energy_unique (T r A) old hw hf0 hf1
    have hB : E (r+1) B = new.energy := TableLimit.energy_unique (T (r+1) B) new hw hf0 hf1
    rw [hO,hB]
    exact hG
  exact bounded_energy_induction S E Good .start c
    ((T 0 .start).energy_mem hw hw1 hf0 hf1).1
    (fun r A => ((T r A).energy_mem hw hw1 hf0 hf1).2) next N hN'
end Green17.CharacteristicRefinement
end
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter
structure CharacteristicLevel {ι : Type} (n : ι → ℕ) where
  Cells : Type
  finiteCells : Fintype Cells
  label : ∀ i, TWord (n i) → Cells
noncomputable instance CharacteristicLevel.instFintypeCells {ι : Type} {n : ι → ℕ}
    (A : CharacteristicLevel n) : Fintype A.Cells := A.finiteCells
structure CharacteristicAdvance {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℝ) (old : CharacteristicLevel n) where
  N : ℕ
  D : ℕ
  r : ℕ
  δ : ℝ
  δpos : 0 < δ
  δle : δ ≤ 1
  rle : r ≤ N
  part : LimitCharacteristicPartitionOver U n old.Cells D (δ/8) r
  good : ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
    (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g
        (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
          (part.label (by positivity) old.label i)) h‖ < ε
noncomputable def CharacteristicAdvance.level {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ}
    {mark : ∀ i, TWord (n i) → Bool} {ε : ℝ} {old : CharacteristicLevel n}
    (A : CharacteristicAdvance U n mark ε old) : CharacteristicLevel n where
  Cells := A.part.Label
  finiteCells := inferInstance
  label := A.part.label (by have := A.δpos; positivity) old.label
noncomputable def CharacteristicAdvance.choose {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℝ) (hε : 0 < ε) (old : CharacteristicLevel n) :
    CharacteristicAdvance U n mark ε old := by
  apply Classical.choice
  obtain ⟨N,D,δ,hδ,hδ1,step⟩ := exists_limit_characteristic_partition_over ε hε
  obtain ⟨r,hr,A,hA⟩ := step U n mark old.label
  exact ⟨⟨N,D,r,δ,hδ,hδ1,hr,A,hA⟩⟩
noncomputable def characteristicCascade {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) : ℕ → CharacteristicLevel n
  | 0 => base
  | k+1 => (CharacteristicAdvance.choose U n mark (ε k) (hε k)
      (characteristicCascade U n mark ε hε base k)).level
noncomputable def characteristicCascadeStep {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    CharacteristicAdvance U n mark (ε k) (characteristicCascade U n mark ε hε base k) :=
  CharacteristicAdvance.choose U n mark (ε k) (hε k) (characteristicCascade U n mark ε hε base k)
noncomputable def characteristicCascadeProject {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    (characteristicCascade U n mark ε hε base (k+1)).Cells →
      (characteristicCascade U n mark ε hε base k).Cells :=
  (characteristicCascadeStep U n mark ε hε base k).part.forget
include invHyp in
theorem characteristicCascade_good {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    ∀ᶠ i in (U : Filter ι), ∀ g h : TWord (n i) → ℂ,
      (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ‖tensorCorr ternaryBaseMass g
          (residual (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0)
            ((characteristicCascade U n mark ε hε base (k+1)).label i)) h‖ < ε k :=
  (characteristicCascadeStep U n mark ε hε base k).good
end Green17.CharacteristicRefinement
end
section
open Filter Set MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
theorem WitnessGridLimit.boundary_of_joint
    {ι Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, Fintype (X i)]
    {w : ∀ i, X i → ℝ} {hw : ∀ i x, 0 ≤ w i x} {hw1 : ∀ i, ∑ x, w i x = 1}
    {V : ∀ i, X i → ℂ} {M o₁ o₂ q : ℝ}
    (hGrid : WitnessGridLimit (l := l) w hw hw1 V M o₁ o₂ q)
    (A : ∀ i, X i → Ω) (μ : ProbabilityMeasure Ω)
    (hμ : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (A i)) l (𝓝 μ))
    (g : Ω → ℂ) (hg : Continuous g) (hgV : ∀ᶠ i in l, g ∘ A i = V i) :
    ((μ : Measure Ω) ((fun x => ‖g x‖) ⁻¹' {M}) = 0) ∧
    (∀ j : ℤ, (μ : Measure Ω) ((Complex.re ∘ g) ⁻¹' {o₁+(j : ℝ)*q}) = 0) ∧
    (∀ j : ℤ, (μ : Measure Ω) ((Complex.im ∘ g) ⁻¹' {o₂+(j : ℝ)*q}) = 0) := by
  obtain ⟨ζ,hζ,hBoundary⟩ := hGrid
  have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ hg
  have h' : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (V i)) l (𝓝 (μ.map hg.measurable.aemeasurable)) := by
    apply H.congr'
    filter_upwards [hgV] with i hi
    rw [empiricalProbability_map _ _ _ _ g hg.measurable,hi]
  have he : μ.map hg.measurable.aemeasurable = ζ := tendsto_nhds_unique h' hζ
  rw [← he] at hBoundary
  obtain ⟨hn,hr,hi⟩ := hBoundary
  simp only [ProbabilityMeasure.toMeasure_map] at hn hr hi
  rw [Measure.map_apply hg.measurable (continuous_norm.measurable (measurableSet_singleton _))] at hn
  refine ⟨hn,fun j => ?_,fun j => ?_⟩
  · have H := hr j
    rw [Measure.map_apply hg.measurable (Complex.continuous_re.measurable (measurableSet_singleton _))] at H
    exact H
  · have H := hi j
    rw [Measure.map_apply hg.measurable (Complex.continuous_im.measurable (measurableSet_singleton _))] at H
    exact H
end Green17.CharacteristicRefinement
end
section
open Filter MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
open Green17 CharacteristicQuantization
structure CharacteristicWitnessData {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (D : ℕ) (q : ℝ) where
  phase : ∀ i, UnitPhaseWord (Fin (n i)) (Fin 3)
  poly : ∀ i, TWord (n i) → ℂ
  clip : ℝ
  shiftRe : ℝ
  shiftIm : ℝ
  good : ∀ᶠ i in (U : Filter ι), (∀ j, (phase i).val j 0 = 1) ∧
    (∀ k, D < ternaryWordDegree k → complexTernaryCoeff (poly i) k = 0) ∧
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (fun x => poly i x * wordProductTest (phase i).val x) ≤ 1
  grid : WitnessGridLimit (l := (U : Filter ι))
    (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
    (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
    (fun i x => poly i x * wordProductTest (phase i).val x) clip shiftRe shiftIm q
noncomputable def CharacteristicWitnessData.value
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {D : ℕ} {q : ℝ}
    (W : CharacteristicWitnessData U n D q) (i : ι) (x : TWord (n i)) : ℂ :=
  W.poly i x * wordProductTest (W.phase i).val x
noncomputable def LimitCharacteristicPartitionOver.witness
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) :
    Fin r → CharacteristicWitnessData U n D q :=
  match A with
  | .start => Fin.elim0
  | .extend old P L M o₁ o₂ h hg => Fin.snoc old.witness ⟨P,L,M,o₁,o₂,h,hg⟩
noncomputable def LimitCharacteristicPartitionOver.evaluate
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (base : Y) (v : Fin r → ℂ) : A.Label :=
  match A with
  | .start => base
  | .extend old _ _ M o₁ o₂ _ _ =>
    (old.evaluate hq base (v ∘ Fin.castSucc),shiftedFiniteLabel M o₁ o₂ q hq (v (Fin.last _)))
theorem LimitCharacteristicPartitionOver.evaluate_empirical
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (base : ∀ i, TWord (n i) → Y) (i : ι) (x : TWord (n i)) :
    A.evaluate hq (base i x) (fun j => (A.witness j).value i x) = A.label hq base i x := by
  induction A with
  | start => rfl
  | @extend r old P L M o₁ o₂ h hg ih =>
    simp only [LimitCharacteristicPartitionOver.evaluate,LimitCharacteristicPartitionOver.witness,
      LimitCharacteristicPartitionOver.label,Function.comp_def,Fin.snoc_castSucc,Fin.snoc_last,
      CharacteristicWitnessData.value]
    exact congrArg (fun y : old.Label => (y,shiftedFiniteLabel M o₁ o₂ q hq
      (L i x * wordProductTest (P i).val x))) ih
theorem LimitCharacteristicPartitionOver.forget_evaluate
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    (b : Y) (v : Fin r → ℂ) : A.forget (A.evaluate hq b v) = b := by
  induction A with
  | start => rfl
  | extend _ _ _ _ _ _ _ _ ih => exact ih _
end Green17.CharacteristicRefinement
end
section
open Filter Set MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
open Green17 CharacteristicQuantization AtomFreeGrid
theorem LimitCharacteristicPartitionOver.evaluate_cell_regular
    {ι : Type} {U : Ultrafilter ι} {n : ι → ℕ} {Y : Type} {D r : ℕ} {q : ℝ}
    (A : LimitCharacteristicPartitionOver U n Y D q r) (hq : 0 < q)
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) (b : Ω → Y) (v : Fin r → Ω → ℂ)
    (hb : ∀ a, MeasurableSet {z | b z = a} ∧ μ (frontier {z | b z = a}) = 0)
    (hv : ∀ j, Continuous (v j))
    (hn : ∀ j, μ ((fun z => ‖v j z‖) ⁻¹' {(A.witness j).clip}) = 0)
    (hr : ∀ j (e : ℤ), μ ((Complex.re ∘ v j) ⁻¹' {(A.witness j).shiftRe+(e : ℝ)*q}) = 0)
    (hi : ∀ j (e : ℤ), μ ((Complex.im ∘ v j) ⁻¹' {(A.witness j).shiftIm+(e : ℝ)*q}) = 0)
    (a : A.Label) :
    MeasurableSet {z | A.evaluate hq (b z) (fun j => v j z) = a} ∧
      μ (frontier {z | A.evaluate hq (b z) (fun j => v j z) = a}) = 0 := by
  induction A with
  | start => exact hb a
  | @extend r old P L M o₁ o₂ h hg ih =>
    let B : LimitCharacteristicPartitionOver U n Y D q (r+1) := .extend old P L M o₁ o₂ h hg
    let b₁ : old.Label := a.1
    let b₂ : Option ↥(shiftedBins M o₁ o₂ q) := a.2
    let E₁ : Set Ω := {z | old.evaluate hq (b z) (fun j => v j.castSucc z) = b₁}
    let E₂ : Set Ω := v (Fin.last r) ⁻¹' clippedComplexCell M o₁ o₂ q (b₂.map Subtype.val)
    change MeasurableSet {z | B.evaluate hq (b z) (fun j => v j z) = a} ∧
      μ (frontier {z | B.evaluate hq (b z) (fun j => v j z) = a}) = 0
    have hE : {z | B.evaluate hq (b z) (fun j => v j z) = a} = E₁ ∩ E₂ := by
      ext z
      simp only [B, E₁, E₂, LimitCharacteristicPartitionOver.evaluate, Function.comp_def,
        mem_ofPred_eq,mem_inter_iff,mem_preimage,← shiftedFiniteLabel_fiber hq]
      exact Prod.ext_iff
    have hOld := ih (fun j => v j.castSucc) (fun j => hv j.castSucc)
      (fun j => by simpa [LimitCharacteristicPartitionOver.witness] using hn j.castSucc)
      (fun j e => by simpa [LimitCharacteristicPartitionOver.witness] using hr j.castSucc e)
      (fun j e => by simpa [LimitCharacteristicPartitionOver.witness] using hi j.castSucc e) b₁
    have hNew : μ (frontier E₂) = 0 :=
      clippedComplexCell_null_frontier (hv (Fin.last r)) μ M o₁ o₂ q hq
        (by simpa [LimitCharacteristicPartitionOver.witness] using hn (Fin.last r))
        (fun e => by simpa [LimitCharacteristicPartitionOver.witness] using hr (Fin.last r) e)
        (fun e => by simpa [LimitCharacteristicPartitionOver.witness] using hi (Fin.last r) e) _
    rw [hE]
    exact ⟨hOld.1.inter ((clippedComplexCell_measurable _ _ _ _ _).preimage (hv _).measurable),
      null_frontier_inter μ hOld.2 hNew⟩
section Cascade
variable {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
variable (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel n)
abbrev CascadeWitnessIndex := (k : ℕ) × Fin ((characteristicCascadeStep U n mark ε hε base) k).r
noncomputable def cascadeWitnessData (j : CascadeWitnessIndex U n mark ε hε base) :
    CharacteristicWitnessData U n ((characteristicCascadeStep U n mark ε hε base) j.1).D (((characteristicCascadeStep U n mark ε hε base) j.1).δ/8) :=
  ((characteristicCascadeStep U n mark ε hε base) j.1).part.witness j.2
noncomputable def cascadeEvaluate (b : base.Cells)
    (v : CascadeWitnessIndex U n mark ε hε base → ℂ) : (k : ℕ) → ((characteristicCascade U n mark ε hε base) k).Cells
  | 0 => b
  | k+1 => ((characteristicCascadeStep U n mark ε hε base) k).part.evaluate (by have := ((characteristicCascadeStep U n mark ε hε base) k).δpos; positivity)
      (cascadeEvaluate b v k) (fun j => v ⟨k,j⟩)
include invHyp in
theorem cascadeEvaluate_coherent (b : base.Cells)
    (v : CascadeWitnessIndex U n mark ε hε base → ℂ) (k : ℕ) :
    characteristicCascadeProject U n mark ε hε base k
      (cascadeEvaluate U n mark ε hε base b v (k+1)) =
      cascadeEvaluate U n mark ε hε base b v k :=
  ((characteristicCascadeStep U n mark ε hε base) k).part.forget_evaluate _ _ _
end Cascade
end Green17.CharacteristicRefinement
end
section
open Filter Set MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement
open Green17
variable {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
variable (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel n)
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
include invHyp in
theorem cascadeEvaluate_cell_regular
    (μ : Measure Ω) (b : Ω → base.Cells) (v : (CascadeWitnessIndex U n mark ε hε base) → Ω → ℂ)
    (hb : ∀ a, MeasurableSet {z | b z = a} ∧ μ (frontier {z | b z = a}) = 0)
    (hv : ∀ j, Continuous (v j))
    (hn : ∀ j, μ ((fun z => ‖v j z‖) ⁻¹' {((cascadeWitnessData U n mark ε hε base) j).clip}) = 0)
    (hr : ∀ j (e : ℤ), μ ((Complex.re ∘ v j) ⁻¹' {((cascadeWitnessData U n mark ε hε base) j).shiftRe+(e : ℝ)*(((characteristicCascadeStep U n mark ε hε base) j.1).δ/8)}) = 0)
    (hi : ∀ j (e : ℤ), μ ((Complex.im ∘ v j) ⁻¹' {((cascadeWitnessData U n mark ε hε base) j).shiftIm+(e : ℝ)*(((characteristicCascadeStep U n mark ε hε base) j.1).δ/8)}) = 0)
    (k : ℕ) (a : ((characteristicCascade U n mark ε hε base) k).Cells) :
    MeasurableSet {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a} ∧
      μ (frontier {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a}) = 0 := by
  induction k with
  | zero => exact hb a
  | succ k ih =>
    let B z := cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k
    exact ((characteristicCascadeStep U n mark ε hε base) k).part.evaluate_cell_regular (by have := ((characteristicCascadeStep U n mark ε hε base) k).δpos; positivity)
      μ B (fun j => v ⟨k,j⟩) ih (fun j => hv ⟨k,j⟩)
      (fun j => hn ⟨k,j⟩) (fun j e => hr ⟨k,j⟩ e) (fun j e => hi ⟨k,j⟩ e) a
include invHyp in
theorem cascadeEvaluate_cell_regular_of_joint
    (μ : ProbabilityMeasure Ω) (b : Ω → base.Cells) (v : (CascadeWitnessIndex U n mark ε hε base) → Ω → ℂ)
    (hb : ∀ a, MeasurableSet {z | b z = a} ∧ (μ : Measure Ω) (frontier {z | b z = a}) = 0)
    (hv : ∀ j, Continuous (v j))
    (E : ∀ i, TWord (n i) → Ω)
    (hμ : Tendsto (fun i => empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (n i)).1 (ternaryWordMass_mem (n i)).2 (E i))
        (U : Filter ι) (𝓝 μ))
    (he : ∀ j, ∀ᶠ i in (U : Filter ι), v j ∘ E i = ((cascadeWitnessData U n mark ε hε base) j).value i)
    (k : ℕ) (a : ((characteristicCascade U n mark ε hε base) k).Cells) :
    MeasurableSet {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a} ∧
      (μ : Measure Ω) (frontier {z | cascadeEvaluate U n mark ε hε base (b z) (fun j => v j z) k = a}) = 0 := by
  have H (j : (CascadeWitnessIndex U n mark ε hε base)) := ((cascadeWitnessData U n mark ε hε base) j).grid.boundary_of_joint E μ hμ (v j) (hv j) (he j)
  exact cascadeEvaluate_cell_regular U n mark ε hε base μ b v hb hv
    (fun j => (H j).1) (fun j e => (H j).2.1 e) (fun j e => (H j).2.2 e) k a
end Green17.CharacteristicRefinement
end
section
namespace Green17
theorem exists_phase_retraction {B : Type*} [AddCommGroup B]
    (E : AddSubgroup B) [DivisibleBy E ℤ] :
    ∃ r : B →+ E, r.comp E.subtype = AddMonoidHom.id E := by
  exact (Module.Baer.of_divisible E).extension_property_addMonoidHom
    E.subtype Subtype.val_injective (AddMonoidHom.id E)
theorem phase_complement_mem_ker {B : Type*} [AddCommGroup B]
    {E : AddSubgroup B} (r : B →+ E) (hr : r.comp E.subtype = AddMonoidHom.id E)
    (x : B) : x - (r x : B) ∈ r.ker := by
  have h : r (r x : B) = r x := DFunLike.congr_fun hr (r x)
  simp [AddMonoidHom.mem_ker, map_sub, h]
theorem phase_relation_eq_zero {B : Type*} [AddCommGroup B]
    {E : AddSubgroup B} (r : B →+ E) (hr : r.comp E.subtype = AddMonoidHom.id E)
    {x : B} (hE : x ∈ E) (hK : x ∈ r.ker) : x = 0 := by
  have h : r x = (⟨x, hE⟩ : E) := DFunLike.congr_fun hr ⟨x, hE⟩
  exact congrArg Subtype.val (h.symm.trans (AddMonoidHom.mem_ker.mp hK))
end Green17
end
section
namespace Green17.PhaseHaar
theorem exists_character_ne_zero {A : Type*} [AddCommGroup A] (x : A) (hx : x ≠ 0) :
    ∃ f : A →+ UnitAddCircle, f x ≠ 0 := by
  let m := addOrderOf x
  let t : ℝ := if m = 0 then 1/2 else 1/(m : ℝ)
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by
    by_cases hm : m = 0
    · norm_num [t,hm]
    · have hm1 : m ≠ 1 := fun he => hx (by have h := addOrderOf_nsmul_eq_zero x; rw [show addOrderOf x = 1 from he, one_nsmul] at h; exact h)
      have hgt : 1 < m := by omega
      have hreal : (1 : ℝ) < m := by exact_mod_cast hgt
      simp only [t,if_neg hm,Set.mem_Ico]
      exact ⟨by positivity,(div_lt_one (by linarith)).mpr hreal⟩
  have ht0 : t ≠ 0 := by
    unfold t
    split <;> positivity
  have htz : (t : UnitAddCircle) ≠ 0 := fun h =>
    ht0 ((AddCircle.coe_eq_zero_iff_of_mem_Ico ht).mp h)
  have hmt : (m : ℤ) • (t : UnitAddCircle) = 0 := by
    by_cases hm : m = 0
    · simp [hm]
    · have hz : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨1,?_⟩
      simp [t,hm,zsmul_eq_mul,hz]
  let H := AddSubgroup.zmultiples x
  let e : ℤ →+ H := (zmultiplesHom A x).codRestrict H (fun n => ⟨n,rfl⟩)
  have he : Function.Surjective e := by
    rintro ⟨y,n,rfl⟩
    exact ⟨n,rfl⟩
  let g : ℤ →+ UnitAddCircle := zmultiplesHom UnitAddCircle (t : UnitAddCircle)
  have hk : e.ker ≤ g.ker := by
    intro n hn
    have hnx : n • x = 0 := congrArg Subtype.val hn
    obtain ⟨j,hj⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hnx
    change n • (t : UnitAddCircle) = 0
    rw [show n = (m : ℤ) * j from hj, mul_comm, mul_smul, hmt, smul_zero]
  let h := e.liftOfSurjective he ⟨g,hk⟩
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    H.subtype Subtype.val_injective h
  refine ⟨f,?_⟩
  have hf1 := DFunLike.congr_fun hf (e 1)
  have hl : h (e 1) = g 1 := by simp [h]
  have h1 : ((e 1 : H) : A) = x := one_zsmul _
  change f ((e 1 : H) : A) = h (e 1) at hf1
  rw [h1,hl] at hf1
  exact hf1.trans_ne (by simpa [g] using htz)
theorem exists_quotient_character_separating {A : Type*} [AddCommGroup A]
    (R : AddSubgroup A) {x : A} (hx : x ∉ R) :
    ∃ f : A →+ UnitAddCircle, (∀ r ∈ R, f r = 0) ∧ f x ≠ 0 := by
  have hx' : (x : A ⧸ R) ≠ 0 := fun h => hx ((QuotientAddGroup.eq_zero_iff x).mp h)
  obtain ⟨f,hf⟩ := exists_character_ne_zero (x : A ⧸ R) hx'
  refine ⟨f.comp (QuotientAddGroup.mk' R), ?_, hf⟩
  intro r hr
  change f (r : A ⧸ R) = 0
  rw [(QuotientAddGroup.eq_zero_iff r).mpr hr,map_zero]
end Green17.PhaseHaar
end
section
open MeasureTheory BoundedContinuousFunction
open scoped Topology
namespace Green17.PhaseHaar
section
variable {X A : Type*} [TopologicalSpace X] [Group A]
variable (φ : A →* (X → Circle)) (hφ : ∀ a, Continuous (φ a))
noncomputable def circleCoordinate (a : A) : X →ᵇ ℂ where
  toFun x := φ a x
  continuous_toFun := continuous_subtype_val.comp (hφ a)
  map_bounded' := ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simpa only [Circle.norm_coe] using (show (1:ℝ)+1 ≤ 2 from le_of_eq (by ring)))⟩
@[simp] theorem circleCoordinate_apply (a : A) (x : X) :
    circleCoordinate φ hφ a x = (φ a x : ℂ) := rfl
private noncomputable def circleCoordinates : A →* (X →ᵇ ℂ) where
  toFun := circleCoordinate φ hφ
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp
private noncomputable def circleAlgebra : MonoidAlgebra ℂ A →ₐ[ℂ] (X →ᵇ ℂ) :=
  MonoidAlgebra.lift ℂ (X →ᵇ ℂ) A (circleCoordinates φ hφ)
private theorem circleAlgebra_apply (w : MonoidAlgebra ℂ A) (x : X) :
    circleAlgebra φ hφ w x = w.coeff.sum (fun a z => z * (φ a x : ℂ)) := by
  simp [circleAlgebra, circleCoordinates, MonoidAlgebra.lift_apply, Finsupp.sum, smul_eq_mul]
private theorem star_mem_circleAlgebra_range {f : X →ᵇ ℂ}
    (hf : f ∈ (circleAlgebra φ hφ).range) : star f ∈ (circleAlgebra φ hφ).range := by
  obtain ⟨w,rfl⟩ := hf
  let z := w.map (starRingEnd ℂ).toAddMonoidHom
  let e : A ↪ A := ⟨Inv.inv, inv_injective⟩
  refine ⟨.ofCoeff <| z.coeff.embDomain e,?_⟩
  ext x
  simp [circleAlgebra_apply,Finsupp.sum_embDomain,z,Finsupp.sum_mapRange_index,e,
    -Circle.coe_inv, Circle.coe_inv_eq_conj]
private noncomputable def circlePolynomials : StarSubalgebra ℂ (X →ᵇ ℂ) where
  toSubalgebra := (circleAlgebra φ hφ).range
  star_mem' := star_mem_circleAlgebra_range φ hφ
private theorem circleCoordinate_mem (a : A) :
    circleCoordinate φ hφ a ∈ circlePolynomials φ hφ := by
  refine ⟨.single a 1,?_⟩
  ext x
  simp [circleAlgebra_apply]
include hφ in
theorem measure_ext_of_circle_moments [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (hsep : ∀ x y : X, x ≠ y → ∃ a, φ a x ≠ φ a y)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a, (∫ x, (φ a x : ℂ) ∂μ) = ∫ x, (φ a x : ℂ) ∂ν) : μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := circlePolynomials φ hφ)
  · intro x y hne
    obtain ⟨a, ha⟩ := hsep x y hne
    use circleCoordinate φ hφ a
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    exact ⟨⟨circleCoordinate φ hφ a,circleCoordinate_mem φ hφ a,rfl⟩,
      fun he => ha (Circle.coe_injective he)⟩
  · intro g hg
    change g ∈ (circleAlgebra φ hφ).range at hg
    obtain ⟨w,hw⟩ := hg
    rw [← hw]
    change (∫ x, circleAlgebra φ hφ w x ∂μ) = ∫ x, circleAlgebra φ hφ w x ∂ν
    simp only [circleAlgebra_apply]
    have hs (ρ : Measure X) [IsFiniteMeasure ρ] :
        (∫ x, w.coeff.sum (fun a z => z * (φ a x : ℂ)) ∂ρ) =
          w.coeff.sum (fun a z => ∫ x, z * (φ a x : ℂ) ∂ρ) :=
      integral_finsetSum _ (fun a _ => ((circleCoordinate φ hφ a).integrable ρ).const_mul _)
    rw [hs μ,hs ν]
    exact Finset.sum_congr rfl (fun a _ => by simp [integral_const_mul,h])
end
end Green17.PhaseHaar
end
section
open MeasureTheory Set
namespace Green17.PhaseHaar
variable {A : Type*} [AddCommGroup A]
def phaseDual (R : AddSubgroup A) : AddSubgroup (A → UnitAddCircle) where
  carrier := {p | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨hp,hpR⟩ ⟨hq,hqR⟩
    exact ⟨fun a b => by simp [Pi.add_apply,hp,hq,add_add_add_comm],
      fun r hr => by simp [Pi.add_apply,hpR r hr,hqR r hr]⟩
  neg_mem' := by
    rintro p ⟨hp,hpR⟩
    exact ⟨fun a b => by simp [Pi.neg_apply,hp,add_comm], fun r hr => by simp [Pi.neg_apply,hpR r hr]⟩
theorem phaseDual_isClosed (R : AddSubgroup A) : IsClosed (phaseDual R : Set (A → UnitAddCircle)) := by
  change IsClosed {p : A → UnitAddCircle | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)}
  have h : {p : A → UnitAddCircle | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)} =
      (⋂ a : A, ⋂ b : A, {p | p (a+b) = p a + p b}) ∩
        (⋂ r : R, {p | p r = 0}) := by
    ext p
    simp
  rw [h]
  apply IsClosed.inter
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply (a+b)) ((continuous_apply a).add (continuous_apply b))
  · exact isClosed_iInter fun r => isClosed_eq (continuous_apply (r : A)) continuous_const
noncomputable instance phaseDual_compact (R : AddSubgroup A) : CompactSpace (phaseDual R) := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact isCompact_iff_compactSpace.mp (phaseDual_isClosed R).isCompact
noncomputable instance phaseDual_polish [Countable A] (R : AddSubgroup A) :
    PolishSpace (phaseDual R) := by
  let : PolishSpace UnitAddCircle :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).isClosedEmbedding.polishSpace
  exact (phaseDual_isClosed R).polishSpace
theorem continuous_evalPhase (R : AddSubgroup A) (a : A) :
    Continuous (fun p : phaseDual R => AddCircle.toCircle (p.val a)) :=
  AddCircle.continuous_toCircle.comp ((continuous_apply a).comp continuous_subtype_val)
theorem phaseDual_separates (R : AddSubgroup A) :
    ∀ p q : phaseDual R, p ≠ q →
      ∃ a, AddCircle.toCircle (p.val a) ≠ AddCircle.toCircle (q.val a) := by
  intro p q hpq
  by_contra! h
  apply hpq
  exact Subtype.ext (funext fun a => AddCircle.injective_toCircle one_ne_zero (h a))
def pullbackPhase {B : Type*} [AddCommGroup B]
    (R : AddSubgroup A) (S : AddSubgroup B) (f : A →+ B)
    (hf : ∀ r ∈ R, f r ∈ S) : phaseDual S →+ phaseDual R where
  toFun p := ⟨fun a => p.val (f a), ⟨fun a b => by
      change p.val (f (a+b)) = p.val (f a) + p.val (f b)
      rw [map_add,p.property.1],
      fun r hr => p.property.2 _ (hf r hr)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
theorem continuous_pullbackPhase {B : Type*} [AddCommGroup B]
    (R : AddSubgroup A) (S : AddSubgroup B) (f : A →+ B)
    (hf : ∀ r ∈ R, f r ∈ S) : Continuous (pullbackPhase R S f hf) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : phaseDual S => fun a : A => p.val (f a))
  exact continuous_pi (fun a => (continuous_apply (f a)).comp continuous_subtype_val)
theorem phaseDual_haar_moment (R : AddSubgroup A)
    [MeasurableSpace (phaseDual R)] [BorelSpace (phaseDual R)]
    [MeasurableAdd₂ (phaseDual R)]
    (μ : Measure (phaseDual R)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (a : A) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
       @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases ha : a ∈ R
  · simp only [if_pos ha]
    have he : (fun p : phaseDual R => (AddCircle.toCircle (p.val a) : ℂ)) =
        fun _ => 1 := by funext p; simp [p.property.2 a ha]
    simp [he]
  · simp only [if_neg ha]
    obtain ⟨f,hf,hne⟩ := exists_quotient_character_separating R ha
    let z : phaseDual R := ⟨f,⟨f.map_add,hf⟩⟩
    have hz : (AddCircle.toCircle (z.val a) : ℂ) ≠ 1 := by
      intro hz'
      apply hne
      exact AddCircle.injective_toCircle one_ne_zero
        ((Circle.coe_eq_one.mp hz').trans AddCircle.toCircle_zero.symm)
    let g (p : phaseDual R) : ℂ := AddCircle.toCircle (p.val a)
    change (∫ p, g p ∂μ) = 0
    have hmul : (fun p => g (z+p)) = fun p => g z * g p := by
      funext p
      exact congrArg (fun t : Circle => (t : ℂ)) (AddCircle.toCircle_add (z.val a) (p.val a))
    have hh := MeasureTheory.integral_add_left_eq_self (μ := μ) g z
    rw [hmul,integral_const_mul] at hh
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hz)
    rw [sub_mul,one_mul,hh,sub_self]
theorem phaseDual_measure_ext [Countable A] (R : AddSubgroup A)
    [MeasurableSpace (phaseDual R)] [BorelSpace (phaseDual R)]
    {μ ν : Measure (phaseDual R)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : A, (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
      ∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂ν) : μ = ν := by
  let φ : Multiplicative A →* (phaseDual R → Circle) := {
    toFun := fun a p => AddCircle.toCircle (p.val a.toAdd)
    map_one' := by
      funext p
      exact congrArg _ (p.property.2 0 R.zero_mem) |>.trans AddCircle.toCircle_zero
    map_mul' := by
      intro a b
      funext p
      change AddCircle.toCircle (p.val (a.toAdd+b.toAdd)) = _
      rw [p.property.1, AddCircle.toCircle_add]
      rfl }
  exact measure_ext_of_circle_moments φ (fun a => continuous_evalPhase R a.toAdd)
    (phaseDual_separates R) h
end Green17.PhaseHaar
end
section
open MeasureTheory Set TopologicalSpace
namespace Green17.PhaseHaar
variable {A : Type*} [AddCommGroup A] [Countable A]
instance phaseDual_measurable (R : AddSubgroup A) : MeasurableSpace (phaseDual R) :=
  borel (phaseDual R)
instance phaseDual_borel (R : AddSubgroup A) : BorelSpace (phaseDual R) := ⟨rfl⟩
variable (R : AddSubgroup A)
def dualFullCompact : PositiveCompacts (phaseDual R) :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩
noncomputable def phaseHaar : Measure (phaseDual R) :=
  Measure.addHaarMeasure (dualFullCompact R)
instance phaseHaar_prob : IsProbabilityMeasure (phaseHaar R) := by
  refine ⟨?_⟩
  exact Measure.addHaarMeasure_self (K₀ := dualFullCompact R)
instance phaseHaar_invariant : (phaseHaar R).IsAddLeftInvariant := by
  unfold phaseHaar
  infer_instance
instance phaseHaar_isHaar : (phaseHaar R).IsAddHaarMeasure := by
  unfold phaseHaar
  infer_instance
theorem phaseHaar_moment (a : A) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂(phaseHaar R)) =
      @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0 :=
  phaseDual_haar_moment R _ a
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
variable {G S B : Type*} [AddCommGroup G] [AddCommGroup B]
def phaseResonance (F : G →+ (S → B)) (D : Set (Fin 3 → S)) :
    AddSubgroup (Fin 3 → G) :=
  (show (Fin 3 → G) →+ (D → B) from
    { toFun := fun a d => ∑ j, F (a j) (d.val j)
      map_zero' := by ext d; simp
      map_add' := by intro a b; ext d; simp [Finset.sum_add_distrib] }).ker
def roleEmbed (j : Fin 3) : G →+ (Fin 3 → G) where
  toFun g k := if j = k then g else 0
  map_zero' := by funext k; simp
  map_add' g h := by funext k; by_cases h : j = k <;> simp [h]
def phaseSum : (Fin 3 → G) →+ G where
  toFun a := ∑ j, a j
  map_zero' := by simp
  map_add' := by intro a b; simp [Finset.sum_add_distrib]
@[simp] theorem phaseSum_roleEmbed (j : Fin 3) (g : G) :
    phaseSum (roleEmbed j g) = g := by
  change (∑ k : Fin 3, if j = k then g else 0) = g
  simp
variable [Countable G]
noncomputable def phaseRole (F : G →+ (S → B)) (D : Set (Fin 3 → S)) (j : Fin 3) :
    phaseDual (phaseResonance F D) →+ phaseDual (⊥ : AddSubgroup G) :=
  pullbackPhase (⊥ : AddSubgroup G) (phaseResonance F D) (roleEmbed j) <| by
    intro r hr
    have : r = 0 := hr
    rw [this,map_zero]
    exact (phaseResonance F D).zero_mem
end Green17.PhaseHaar
end
section
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology
namespace Green17.PhaseHaar
variable {A : Type*} [AddCommGroup A] [Countable A]
noncomputable def phaseTest (R : AddSubgroup A) (a : A) :
    phaseDual R →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => AddCircle.toCircle (p.val a),
      continuous_subtype_val.comp (continuous_evalPhase R a)⟩
omit [Countable A] in
@[simp] theorem phaseTest_apply (R : AddSubgroup A) (a : A) (p : phaseDual R) :
    phaseTest R a p = (AddCircle.toCircle (p.val a) : ℂ) := rfl
end Green17.PhaseHaar
end
section
open Filter
open scoped BigOperators
namespace Green17
abbrev ScalarPhaseArray (N : ℕ → ℕ) := (n : ℕ) → Fin (N n) → AddCircle (1 : ℝ)
noncomputable def scalarPhaseEnergy {N : ℕ → ℕ} (v : ScalarPhaseArray N) (n : ℕ) : ℝ :=
  ∑ i, ‖v n i‖ ^ 2
noncomputable def boundedPhaseSubgroup (N : ℕ → ℕ) (U : Filter ℕ) :
    AddSubgroup (ScalarPhaseArray N) where
  carrier := {v | ∃ M : ℝ, ∀ᶠ n in U, scalarPhaseEnergy v n ≤ M}
  zero_mem' := ⟨0, Filter.Eventually.of_forall (by intro n; simp [scalarPhaseEnergy])⟩
  neg_mem' := by
    rintro v ⟨M, hM⟩
    exact ⟨M, hM.mono (by intro n hn; simpa [scalarPhaseEnergy] using hn)⟩
  add_mem' := by
    rintro v w ⟨M, hM⟩ ⟨K, hK⟩
    refine ⟨2 * (M + K), (hM.and hK).mono ?_⟩
    rintro n ⟨hv, hw⟩
    calc
      scalarPhaseEnergy (v + w) n ≤ ∑ i, (2 * (‖v n i‖ ^ 2 + ‖w n i‖ ^ 2)) := by
        unfold scalarPhaseEnergy
        apply Finset.sum_le_sum
        intro i _
        change ‖v n i + w n i‖ ^ 2 ≤ _
        have h := norm_add_le (v n i) (w n i)
        have hs := mul_self_le_mul_self (norm_nonneg _) h
        nlinarith [sq_nonneg (‖v n i‖ - ‖w n i‖)]
      _ = 2 * (scalarPhaseEnergy v n + scalarPhaseEnergy w n) := by
        unfold scalarPhaseEnergy
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by linarith
theorem exists_circle_root_norm_le (x : AddCircle (1 : ℝ)) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : AddCircle (1 : ℝ), m • y = x ∧ ‖y‖ ≤ ‖x‖ := by
  obtain ⟨a⟩ := x
  change ∃ y : AddCircle (1 : ℝ), m • y = (a : AddCircle (1 : ℝ)) ∧
    ‖y‖ ≤ ‖(a : AddCircle (1 : ℝ))‖
  let b : ℝ := a - (round a : ℝ)
  have hmc : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨(↑(b / (m : ℝ)) : AddCircle (1 : ℝ)), ?_, ?_⟩
  · rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hmc]
    simp [b]
  · calc
      ‖(↑(b / (m : ℝ)) : AddCircle (1 : ℝ))‖ ≤ ‖b / (m : ℝ)‖ :=
        QuotientAddGroup.norm_mk_le_norm
      _ ≤ |b| := by
        rw [Real.norm_eq_abs, abs_div]
        have h : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        exact div_le_self (abs_nonneg _) h
      _ = ‖(a : AddCircle (1 : ℝ))‖ := by
        simp only [b, AddCircle.norm_eq, inv_one, one_mul, mul_one]
noncomputable abbrev boundedPhase_divisible (N : ℕ → ℕ) (U : Filter ℕ) :
    DivisibleBy (boundedPhaseSubgroup N U) ℤ := by
  classical
  have hr : ∀ x : boundedPhaseSubgroup N U, ∀ m : ℤ, m ≠ 0 →
      ∃ y : boundedPhaseSubgroup N U, m • y = x := by
    intro x m hm
    let y : ScalarPhaseArray N := fun n i => Classical.choose
      (exists_circle_root_norm_le (x.val n i) m hm)
    have hy : ∀ n i, m • y n i = x.val n i ∧ ‖y n i‖ ≤ ‖x.val n i‖ :=
      fun n i => Classical.choose_spec (exists_circle_root_norm_le (x.val n i) m hm)
    obtain ⟨M, hM⟩ := x.property
    have hmem : y ∈ boundedPhaseSubgroup N U := by
      refine ⟨M, hM.mono ?_⟩
      intro n hn
      apply le_trans _ hn
      unfold scalarPhaseEnergy
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (hy n i).2 2
    refine ⟨⟨y, hmem⟩, ?_⟩
    apply Subtype.ext
    funext n i
    exact (hy n i).1
  exact
    { div := fun x m => if hm : m = 0 then 0 else Classical.choose (hr x m hm)
      div_zero := by intro x; simp
      div_cancel := by
        intro m x hm
        simp only [dif_neg hm]
        exact Classical.choose_spec (hr x m hm) }
theorem exists_boundedPhase_retraction (N : ℕ → ℕ) (U : Filter ℕ) :
    ∃ r : ScalarPhaseArray N →+ boundedPhaseSubgroup N U,
      r.comp (boundedPhaseSubgroup N U).subtype =
        AddMonoidHom.id (boundedPhaseSubgroup N U) := by
  let _ := boundedPhase_divisible N U
  exact exists_phase_retraction _
end Green17
end
section
open Filter
open scoped BigOperators Topology
namespace Green17
theorem energy_tendsto_atTop_of_not_bounded {N : ℕ → ℕ} (U : Ultrafilter ℕ)
    (v : ScalarPhaseArray N) (h : v ∉ boundedPhaseSubgroup N U) :
    Tendsto (scalarPhaseEnergy v) (U : Filter ℕ) atTop := by
  refine tendsto_atTop.2 fun C => ?_
  have hnot : ¬ (∀ᶠ n in (U : Filter ℕ), scalarPhaseEnergy v n ≤ C) :=
    fun hC => h ⟨C, hC⟩
  exact (Ultrafilter.eventually_not.2 hnot).mono fun _ hx => (lt_of_not_ge hx).le
theorem norm_prod_le_exp_neg_deficit {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∏ i ∈ s, z i‖ ≤ Real.exp (-(∑ i ∈ s, (1 - ‖z i‖))) := by
  rw [Complex.norm_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    exact norm_nonneg (z i)
  · intro i _
    simpa only [neg_sub, sub_add_cancel] using Real.add_one_le_exp (‖z i‖ - 1)
end Green17
end
section
open Filter
open scoped BigOperators Topology
namespace Green17
theorem weighted_anchored_pair_sq (a b : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(a : ℂ) + (b : ℂ) * z‖ ^ 2 =
      (a + b) ^ 2 - a * b * ‖z - 1‖ ^ 2 := by
  have hx : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz] at h
    simp [Complex.normSq_apply, pow_two] at h ⊢
    exact h.symm
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero, zero_add]
  linear_combination (b ^ 2 + a * b) * hx
theorem anchored_phase_deficit {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) {o j : ι} (ho : o ∈ s) (hj : j ∈ s)
    (hanchor : z o = 1) :
    w o * w j * ‖z j - 1‖ ^ 2 ≤
      2 * (1 - ‖∑ i ∈ s, (w i : ℂ) * z i‖) := by
  let m := ∑ i ∈ s, (w i : ℂ) * z i
  have hnorm (t : Finset ι) (ht : t ⊆ s) :
      ‖∑ i ∈ t, (w i : ℂ) * z i‖ ≤ ∑ i ∈ t, w i := by
    calc
      _ ≤ ∑ i ∈ t, ‖(w i : ℂ) * z i‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i (ht hi)),
          hz i (ht hi), mul_one]
  have hm : ‖m‖ ≤ 1 := (hnorm s (fun _ h => h)).trans (le_of_eq hs)
  by_cases he : j = o
  · subst j
    rw [hanchor, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    linarith
  let t := (s.erase o).erase j
  have ht : t ⊆ s := fun _ hi => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hjo : j ∈ s.erase o := Finset.mem_erase.mpr ⟨he, hj⟩
  have hsumw : (∑ i ∈ t, w i) + (w o + w j) = 1 := by
    have h1 := Finset.sum_erase_add (s := s) w ho
    have h2 := Finset.sum_erase_add (s := s.erase o) w hjo
    change (∑ i ∈ t, w i) + w j = _ at h2
    linarith
  let p : ℂ := (w o : ℂ) + (w j : ℂ) * z j
  have hsumm : m = (∑ i ∈ t, (w i : ℂ) * z i) + p := by
    have h1 := Finset.sum_erase_add (s := s) (fun i => (w i : ℂ) * z i) ho
    have h2 := Finset.sum_erase_add (s := s.erase o) (fun i => (w i : ℂ) * z i) hjo
    change (∑ i ∈ t, (w i : ℂ) * z i) + (w j : ℂ) * z j = _ at h2
    dsimp [m, p]
    rw [← h1, ← h2, hanchor, mul_one, add_assoc, add_comm ((w j : ℂ) * z j)]
  have hp : ‖p‖ ≤ w o + w j := by
    calc
      _ ≤ ‖(w o : ℂ)‖ + ‖(w j : ℂ) * z j‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_mul, hz j hj, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw o ho), abs_of_nonneg (hw j hj)]
  have hwle : w o + w j ≤ 1 := by
    have hnon : 0 ≤ ∑ i ∈ t, w i := Finset.sum_nonneg fun i hi => hw i (ht hi)
    linarith
  have hcomp : w o + w j - ‖p‖ ≤ 1 - ‖m‖ := by
    have hM : ‖m‖ ≤ (∑ i ∈ t, w i) + ‖p‖ := by
      rw [hsumm]
      exact (norm_add_le _ _).trans (add_le_add (hnorm t ht) (le_refl _))
    linarith
  have hpair := weighted_anchored_pair_sq (w o) (w j) (z j) (hz j hj)
  change ‖p‖ ^ 2 = _ at hpair
  have hprod : (w o + w j - ‖p‖) * (w o + w j + ‖p‖) ≤ (1 - ‖m‖) * 2 := by
    apply mul_le_mul hcomp (by linarith) (add_nonneg (add_nonneg (hw o ho) (hw j hj)) (norm_nonneg _)) (sub_nonneg.mpr hm)
  change _ ≤ 2 * (1 - ‖m‖)
  nlinarith only [hpair, hprod]
theorem four_norm_le_unit_circle_chord (x : AddCircle (1 : ℝ)) :
    4 * ‖x‖ ≤ ‖(AddCircle.toCircle x : ℂ) - 1‖ := by
  obtain ⟨a⟩ := x
  change 4 * ‖(a : AddCircle (1 : ℝ))‖ ≤ ‖(AddCircle.toCircle (a : AddCircle (1 : ℝ)) : ℂ) - 1‖
  let b : ℝ := a - (round a : ℝ)
  have hb : (b : AddCircle (1 : ℝ)) = a := by simp [b]
  have hnorm : ‖(a : AddCircle (1 : ℝ))‖ = |b| := by
    simp only [b, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  have hbsmall : |b| ≤ 1 / 2 := by
    rw [← hnorm]
    simpa using (AddCircle.norm_le_half_period (1 : ℝ) (x := (a : AddCircle (1 : ℝ)))
      (by norm_num : (1 : ℝ) ≠ 0))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpib : |Real.pi * b| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith [mul_le_mul_of_nonneg_left hbsmall hpi.le]
  have hsin := Real.mul_abs_le_abs_sin hpib
  rw [abs_mul, abs_of_pos hpi, ← mul_assoc, div_mul_cancel₀ _ hpi.ne'] at hsin
  rw [hnorm, ← hb, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hex : Complex.exp (↑(2 * Real.pi / 1 * b) * Complex.I) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * b) : ℂ)) := by
    simp [div_one, mul_comm]
  rw [hex, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : (2 * Real.pi * b) / 2 = Real.pi * b := by ring
  rw [hs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith
theorem anchored_circle_energy_le_deficit {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (a : ι → AddCircle (1 : ℝ))
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    {o j : ι} (ho : o ∈ s) (hj : j ∈ s) (hanchor : a o = 0) :
    16 * w o * w j * ‖a j‖ ^ 2 ≤
      2 * (1 - ‖∑ i ∈ s, (w i : ℂ) * (AddCircle.toCircle (a i) : ℂ)‖) := by
  have h := anchored_phase_deficit s w
    (fun i => (AddCircle.toCircle (a i) : ℂ)) hw hs
    (fun i _ => Circle.norm_coe _) ho hj (by simp [hanchor])
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * ‖a j‖)
    (four_norm_le_unit_circle_chord (a j)) 2
  have hmul := mul_le_mul_of_nonneg_left hc (mul_nonneg (hw o ho) (hw j hj))
  calc
    _ = w o * w j * (4 * ‖a j‖) ^ 2 := by ring
    _ ≤ _ := hmul.trans h
end Green17
end
section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Green17.PhaseHaar
variable {G S : Type*} [AddCommGroup G] [Countable G] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
def atomArray (a : Fin 3 → G) (d : D) : ScalarPhaseArray N :=
  ∑ j, F (a j) (d.val j)
def wordPhase (n : ℕ) (x : Fin (N n) → D) :
    phaseDual (phaseResonance F D) :=
  ⟨fun a => ∑ i, atomArray F D a (x i) n i, ⟨by
    intro a b
    simp [atomArray,Finset.sum_add_distrib],
    by
      intro a ha
      have hz : ∀ d : D, atomArray F D a d = 0 := by
        intro d
        exact congrFun (show (fun d : D => atomArray F D a d) = 0 from ha) d
      simp [hz]⟩⟩
omit [Countable G] in
theorem wordPhase_character (n : ℕ) (x : Fin (N n) → D) (a : Fin 3 → G) :
    (AddCircle.toCircle ((wordPhase F D n x).val a) : ℂ) =
      ∏ i, (AddCircle.toCircle (atomArray F D a (x i) n i) : ℂ) := by
  have h (t : Finset (Fin (N n))) :
      (AddCircle.toCircle (∑ i ∈ t, atomArray F D a (x i) n i) : ℂ) =
        ∏ i ∈ t, (AddCircle.toCircle (atomArray F D a (x i) n i) : ℂ) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hit ih => simp [Finset.sum_insert hit,Finset.prod_insert hit,AddCircle.toCircle_add,ih]
  exact h Finset.univ
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Green17.PhaseHaar
variable {J : Type*} [Countable J] {N : ℕ → ℕ} (U : Ultrafilter ℕ)
variable (A : J → Fin 3 → ScalarPhaseArray N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
variable (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
  AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ)))
def boundedPhaseFamily (j : J) (s : Fin 3) : ScalarPhaseArray N :=
  (r (A j s)).val
def complementaryPhaseFamily (j : J) (s : Fin 3) : ScalarPhaseArray N :=
  A j s - boundedPhaseFamily U A r j s
def complementaryPhaseLift : FreeAbelianGroup J →+ (Fin 3 → ScalarPhaseArray N) :=
  FreeAbelianGroup.lift (complementaryPhaseFamily U A r)
abbrev ComplementPhaseGroup := (complementaryPhaseLift U A r).range
def complementPhaseInclusion :
    ComplementPhaseGroup U A r →+ (Fin 3 → ScalarPhaseArray N) :=
  (complementaryPhaseLift U A r).range.subtype
theorem complementPhaseInclusion_injective : Function.Injective (complementPhaseInclusion U A r) :=
  Subtype.val_injective
instance complementPhaseGroup_countable : Countable (ComplementPhaseGroup U A r) :=
  (AddMonoidHom.rangeRestrict_surjective (complementaryPhaseLift U A r)).countable
def complementPhaseIndex (j : J) : ComplementPhaseGroup U A r :=
  (complementaryPhaseLift U A r).rangeRestrict (FreeAbelianGroup.of j)
theorem complementPhaseIndex_apply (j : J) (s : Fin 3) :
    complementPhaseInclusion U A r (complementPhaseIndex U A r j) s =
      complementaryPhaseFamily U A r j s := by
  change complementaryPhaseLift U A r (FreeAbelianGroup.of j) s = _
  simp [complementaryPhaseLift]
include hr in
theorem complementPhaseInclusion_ker (g : ComplementPhaseGroup U A r) (s : Fin 3) :
    complementPhaseInclusion U A r g s ∈ r.ker := by
  obtain ⟨g,hg⟩ := g
  obtain ⟨q,rfl⟩ := hg
  change complementaryPhaseLift U A r q s ∈ r.ker
  induction q using FreeAbelianGroup.induction_on with
  | zero => simp
  | of j =>
    rw [show complementaryPhaseLift U A r (FreeAbelianGroup.of j) s =
      complementaryPhaseFamily U A r j s from complementPhaseIndex_apply U A r j s]
    exact phase_complement_mem_ker r hr (A j s)
  | neg q ih =>
    rw [map_neg, Pi.neg_apply]
    exact r.ker.neg_mem ih
  | add p q hp hq =>
    rw [map_add,Pi.add_apply]
    exact r.ker.add_mem hp hq
theorem complementPhaseInclusion_anchor (hA : ∀ j, A j 0 = 0)
    (g : ComplementPhaseGroup U A r) :
    complementPhaseInclusion U A r g 0 = 0 := by
  obtain ⟨g,hg⟩ := g
  obtain ⟨q,rfl⟩ := hg
  change complementaryPhaseLift U A r q 0 = 0
  induction q using FreeAbelianGroup.induction_on with
  | zero => simp
  | of j =>
    rw [show complementaryPhaseLift U A r (FreeAbelianGroup.of j) 0 =
      complementaryPhaseFamily U A r j 0 from complementPhaseIndex_apply U A r j 0]
    simp [complementaryPhaseFamily,boundedPhaseFamily,hA]
  | neg q ih => simp [ih]
  | add p q hp hq => simp [hp,hq]
theorem boundedPhaseFamily_eventually_energy (j : J) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ᶠ n in (U : Filter ℕ),
      (∑ i, ∑ s : Fin 3, ternaryNoiseWeight s * ‖boundedPhaseFamily U A r j s n i‖^2) ≤ E₀ := by
  have hk (s : Fin 3) : (r (A j s)).val ∈ (boundedPhaseSubgroup N (U : Filter ℕ)) := (r (A j s)).property
  choose M hM using hk
  refine ⟨∑ s, max (M s) 0,Finset.sum_nonneg fun _ _ => le_max_right _ _,?_⟩
  have hf : ∀ᶠ n in (U : Filter ℕ), ∀ s, scalarPhaseEnergy (boundedPhaseFamily U A r j s) n ≤ M s :=
    Filter.eventually_all.mpr hM
  filter_upwards [hf] with n hn
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  refine (le_trans ?_ (hn s)).trans (le_max_left _ _)
  unfold scalarPhaseEnergy
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_left (sq_nonneg _)
  fin_cases s <;> norm_num [ternaryNoiseWeight]
end Green17.PhaseHaar
end
section
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology ENNReal
namespace Green17.PhaseHaar
variable {A E : Type*} [AddCommGroup A] [Countable A]
variable [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
variable (R : AddSubgroup A)
omit [Countable A] [HasOuterApproxClosed E] in
private theorem weighted_phase_integral {L : Type*} [RCLike L]
    (μ : Measure (phaseDual R × E)) (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (f : phaseDual R →ᵇ L) :
    (∫ x, f x ∂((μ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst)) =
      ∫ z, (g z.2) • f z.1 ∂μ := by
  rw [integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hm : Measurable (fun z : phaseDual R × E => ENNReal.ofReal (g z.2)) :=
    (g.continuous.measurable.comp measurable_snd).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (hg z.2)]
omit [HasOuterApproxClosed E] in
theorem phaseWeighted_measure_ext
    (μ ν : Measure (phaseDual R × E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ a : A, (∫ z, g z.2 • phaseTest R a z.1 ∂μ) =
        ∫ z, g z.2 • phaseTest R a z.1 ∂ν) :
    (μ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst =
      (ν.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst := by
  let m (ρ : Measure (phaseDual R × E)) :=
    (ρ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst
  have fin (ρ : Measure (phaseDual R × E)) [IsFiniteMeasure ρ] :
      IsFiniteMeasure (m ρ) := by
    have hi : Integrable (fun z : phaseDual R × E => g z.2) ρ :=
      (g.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable ρ
    have : IsFiniteMeasure (ρ.withDensity (fun z => ENNReal.ofReal (g z.2))) :=
      isFiniteMeasure_withDensity_ofReal hi.2
    exact ⟨by dsimp only [m]; rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ];
              exact measure_lt_top _ _⟩
  have : IsFiniteMeasure (m μ) := fin μ
  have : IsFiniteMeasure (m ν) := fin ν
  change m μ = m ν
  apply phaseDual_measure_ext R
  intro a
  simp only [m,← phaseTest_apply R a]
  rw [weighted_phase_integral R μ g hg,weighted_phase_integral R ν g hg]
  exact h a
omit [HasOuterApproxClosed E] in
theorem phaseMixed_limit_moment
    [SecondCountableTopology E] {ι : Type*} {U : Filter ι} [NeBot U]
    (ξs : ι → ProbabilityMeasure (phaseDual R × E))
    (ξ : ProbabilityMeasure (phaseDual R × E))
    (hξ : Tendsto ξs U (𝓝 ξ))
    (a : A) (g : E →ᵇ ℝ)
    (hzero : a ∉ R →
      Tendsto (fun i => ∫ z, g z.2 • phaseTest R a z.1 ∂(ξs i).val) U (𝓝 0)) :
    (∫ z, g z.2 • phaseTest R a z.1 ∂ξ.val) =
    ∫ z, g z.2 • phaseTest R a z.1 ∂((phaseHaar R).prod (ξ.val.map Prod.snd)) := by
  have : IsProbabilityMeasure ξ.val := ξ.prop
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have he :
      (∫ z, g z.2 • phaseTest R a z.1 ∂((phaseHaar R).prod (ξ.val.map Prod.snd))) =
      (∫ v, phaseTest R a v ∂(phaseHaar R)) * (∫ z, (g z.2 : ℂ) ∂ξ.val) := by
    simp_rw [Complex.real_smul, mul_comm ((g _) : ℂ)]
    rw [integral_prod_mul (fun v => phaseTest R a v) (fun y => (g y : ℂ))]
    rw [integral_map measurable_snd.aemeasurable]
    exact ((Complex.continuous_ofReal.comp g.continuous).measurable).aestronglyMeasurable
  rw [he]
  simp only [phaseTest_apply,phaseHaar_moment]
  by_cases ha : a ∈ R
  · simp only [if_pos ha,one_mul]
    have hp (p : phaseDual R) : p.val a = 0 := p.property.2 a ha
    simp [hp,Complex.real_smul]
  · simp only [if_neg ha,zero_mul]
    let G : (phaseDual R × E) →ᵇ ℂ :=
      (g.comp Complex.ofReal RCLike.lipschitzWith_ofReal).compContinuous ⟨Prod.snd,continuous_snd⟩ *
        (phaseTest R a).compContinuous ⟨Prod.fst,continuous_fst⟩
    have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hξ G
    have hg (z : phaseDual R × E) : G z = g z.2 • phaseTest R a z.1 := by
      simp [G,Complex.real_smul]
    simp only [hg] at hG
    have hh := tendsto_nhds_unique hG (hzero ha)
    calc
      _ = (∫ (z : phaseDual R × E), (g z.2) • phaseTest R a z.1 ∂ξ.val) :=
        integral_congr_ae (Eventually.of_forall fun z =>
          congrArg (fun w : ℂ => (g z.2) • w) (phaseTest_apply R a z.1).symm)
      _ = 0 := hh
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Topology ENNReal
namespace Green17.PhaseHaar
variable {A E : Type*} [AddCommGroup A] [Countable A]
variable [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
variable (R : AddSubgroup A)
theorem phaseMixed_lipschitz_measure_ext
    (μ ν : Measure (phaseDual R × E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (a : A) (g : E →ᵇ ℝ), (∃ L, LipschitzWith L g) →
      (∫ z, g z.2 • phaseTest R a z.1 ∂μ) =
        ∫ z, g z.2 • phaseTest R a z.1 ∂ν) : μ = ν := by
  apply Measure.ext_prod
  intro S T hS hT
  let proj (ρ : Measure (phaseDual R × E)) := (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd
  have hpart (ρ : Measure (phaseDual R × E)) (U : Set E) (hU : MeasurableSet U) :
      proj ρ U = ρ (S ×ˢ U) := by
    rw [show proj ρ = (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hU,Measure.restrict_apply (measurable_snd hU)]
    congr 1
    ext z
    simp [and_comm]
  have fin (ρ : Measure (phaseDual R × E)) [IsFiniteMeasure ρ] : IsFiniteMeasure (proj ρ) :=
    ⟨by rw [hpart ρ univ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure (proj μ) := fin μ
  have : IsFiniteMeasure (proj ν) := fin ν
  have hclosed (U : Set E) (hU : IsClosed U) : proj μ U = proj ν U := by
    let δ (n : ℕ) : ℝ := 1/(n+1)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let q (n : ℕ) := thickenedIndicator (hδ n) U
    let g (n : ℕ) : E →ᵇ ℝ := (q n).comp NNReal.toReal NNReal.isometry_coe.lipschitz
    have hreal (n : ℕ) (x : E) : g n x = (q n x : ℝ) := rfl
    have hg (n : ℕ) : ∀ x, 0 ≤ g n x := fun x => NNReal.coe_nonneg _
    have hl (n : ℕ) : ∃ L, LipschitzWith L (g n) :=
      ⟨_,NNReal.isometry_coe.lipschitz.comp (lipschitzWith_thickenedIndicator (hδ n) U)⟩
    have he (ρ : Measure (phaseDual R × E)) (n : ℕ) :
        ((ρ.withDensity (fun z => ENNReal.ofReal (g n z.2))).map Prod.fst) S =
        ∫⁻ x, (q n x : ℝ≥0∞) ∂(proj ρ) := by
      rw [Measure.map_apply measurable_fst hS,withDensity_apply _ (measurable_fst hS)]
      change _ = ∫⁻ x, (q n x : ℝ≥0∞) ∂((ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd)
      rw [lintegral_map (q n).continuous.measurable.coe_nnreal_ennreal measurable_snd]
      simp_rw [hreal,ENNReal.ofReal_coe_nnreal]
    have hi (n : ℕ) :
        (∫⁻ x, (q n x : ℝ≥0∞) ∂(proj μ)) = ∫⁻ x, (q n x : ℝ≥0∞) ∂(proj ν) := by
      rw [← he μ n,← he ν n]
      exact congrArg (fun ρ : Measure (phaseDual R) => ρ S)
        (phaseWeighted_measure_ext R μ ν (g n) (hg n) (fun a => h a (g n) (hl n)))
    have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed (proj μ) hU hδ hlim
    have h2 := tendsto_lintegral_thickenedIndicator_of_isClosed (proj ν) hU hδ hlim
    change Tendsto (fun n => ∫⁻ x, (q n x : ℝ≥0∞) ∂(proj μ)) atTop (𝓝 (proj μ U)) at h1
    simp_rw [hi] at h1
    exact tendsto_nhds_unique h1 h2
  have eqproj : proj μ = proj ν := by
    apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
    · exact hclosed
    · exact hclosed univ isClosed_univ
    · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  rw [← hpart μ T hT, eqproj, hpart ν T hT]
theorem phaseMixed_lipschitz_limit_independent
    [SecondCountableTopology E] {ι : Type*} {U : Filter ι} [NeBot U]
    (ξs : ι → ProbabilityMeasure (phaseDual R × E))
    (ξ : ProbabilityMeasure (phaseDual R × E))
    (hξ : Tendsto ξs U (𝓝 ξ))
    (hzero : ∀ a : A, a ∉ R → ∀ g : E →ᵇ ℝ, (∃ L, LipschitzWith L g) →
      Tendsto (fun i => ∫ z, g z.2 • phaseTest R a z.1 ∂(ξs i).val) U (𝓝 0)) :
    ξ.val = (phaseHaar R).prod (ξ.val.map Prod.snd) := by
  have : IsProbabilityMeasure ξ.val := ξ.prop
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  exact phaseMixed_lipschitz_measure_ext R _ _ (fun a g hg =>
    phaseMixed_limit_moment R ξs ξ hξ a g (fun ha => hzero a ha g hg))
end Green17.PhaseHaar
end
section
open Filter
open scoped BigOperators Topology
namespace Green17
theorem exists_subset_weight_between {I : Type*} [DecidableEq I]
    (s : Finset I) (h : I → ℝ) (t : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (h1 : ∀ i ∈ s, h i ≤ 1)
    (ht : 0 ≤ t) (hreach : t ≤ ∑ i ∈ s, h i) :
    ∃ u ⊆ s, t ≤ ∑ i ∈ u, h i ∧ (∑ i ∈ u, h i) ≤ t + 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
    · exact hreach
    · simpa using (show 0 ≤ t + 1 by linarith)
  | @insert a s ha ih =>
    by_cases hp : t ≤ ∑ i ∈ s, h i
    · obtain ⟨u, hu, hul, huh⟩ := ih
        (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)) hp
      exact ⟨u, hu.trans (Finset.subset_insert _ _), hul, huh⟩
    · refine ⟨insert a s, Finset.Subset.refl _, hreach, ?_⟩
      rw [Finset.sum_insert ha]
      linarith [h1 a (Finset.mem_insert_self _ _)]
theorem exists_subset_large_deficit_small_influence {I : Type*} [DecidableEq I]
    (s : Finset I) (h inf : I → ℝ) (t κ B : ℝ)
    (hh0 : ∀ i ∈ s, 0 ≤ h i) (hh1 : ∀ i ∈ s, h i ≤ 1)
    (hi0 : ∀ i ∈ s, 0 ≤ inf i)
    (ht : 0 ≤ t) (hκ : 0 < κ)
    (hbudget : (∑ i ∈ s, inf i) ≤ B)
    (hlarge : κ * t + B ≤ κ * (∑ i ∈ s, h i)) :
    ∃ u ⊆ s, t ≤ ∑ i ∈ u, h i ∧ (∑ i ∈ u, h i) ≤ t + 1 ∧
      (∑ i ∈ u, inf i) ≤ κ * (t + 1) := by
  classical
  let good := s.filter (fun i => inf i ≤ κ * h i)
  let bad := s.filter (fun i => ¬inf i ≤ κ * h i)
  have hg : good ⊆ s := Finset.filter_subset _ _
  have hb : bad ⊆ s := Finset.filter_subset _ _
  have hbad : κ * (∑ i ∈ bad, h i) ≤ B := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ bad, inf i := Finset.sum_le_sum fun i hi =>
        (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      _ ≤ ∑ i ∈ s, inf i := Finset.sum_le_sum_of_subset_of_nonneg hb
        (fun i hi _ => hi0 i hi)
      _ ≤ B := hbudget
  have hsplit : ∑ i ∈ good, h i + ∑ i ∈ bad, h i = ∑ i ∈ s, h i :=
    Finset.sum_filter_add_sum_filter_not s (fun i => inf i ≤ κ * h i) h
  have hgreach : t ≤ ∑ i ∈ good, h i := by
    apply (mul_le_mul_iff_right₀ hκ).mp
    have hsplit' := congrArg (fun x : ℝ => κ * x) hsplit
    rw [mul_add] at hsplit'
    linarith
  obtain ⟨u, hu, hreach, hupper⟩ := exists_subset_weight_between good h t
    (fun i hi => hh0 i (hg hi)) (fun i hi => hh1 i (hg hi)) ht hgreach
  refine ⟨u, hu.trans hg, hreach, hupper, ?_⟩
  calc
    _ ≤ ∑ i ∈ u, κ * h i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (hu hi)).2
    _ = κ * ∑ i ∈ u, h i := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hupper hκ.le
theorem eventually_exists_coordinate_deletion_of_tendsto_atTop
    (F : Filter ℕ) (N : ℕ → ℕ) (h inf : (n : ℕ) → Fin (N n) → ℝ)
    (hh0 : ∀ n i, 0 ≤ h n i) (hh1 : ∀ n i, h n i ≤ 1)
    (hi0 : ∀ n i, 0 ≤ inf n i)
    (hescape : Tendsto (fun n => ∑ i, h n i) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ i, inf n i) ≤ B)
    (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∀ᶠ n in F, ∃ u : Finset (Fin (N n)),
      t ≤ ∑ i ∈ u, h n i ∧ (∑ i ∈ u, inf n i) ≤ ε := by
  let κ := ε / (t + 1)
  have hκ : 0 < κ := div_pos hε (by linarith)
  have hsmall : κ * (t + 1) = ε := div_mul_cancel₀ _ (by linarith)
  filter_upwards [hbudget, tendsto_atTop.1 hescape ((κ * t + B) / κ)] with n hn hn'
  obtain ⟨u, _, hlo, _, hhi⟩ := exists_subset_large_deficit_small_influence
    Finset.univ (h n) (inf n) t κ B (fun i _ => hh0 n i) (fun i _ => hh1 n i)
    (fun i _ => hi0 n i) ht hκ hn (by
      simpa only [mul_comm κ] using (div_le_iff₀ hκ).mp hn')
  exact ⟨u, hlo, hhi.trans_eq hsmall⟩
theorem norm_independent_phase_test_le {X Y : Type*}
    (s : Finset X) (t : Finset Y) (wx : X → ℝ) (wy : Y → ℝ)
    (zx : X → ℂ) (zy fn : Y → ℂ)
    (hy0 : ∀ j ∈ t, 0 ≤ wy j) (hy1 : ∑ j ∈ t, wy j = 1)
    (hzy : ∀ j ∈ t, ‖zy j‖ ≤ 1) (hfn : ∀ j ∈ t, ‖fn j‖ ≤ 1) :
    ‖∑ i ∈ s, ∑ j ∈ t, ((wx i : ℂ) * zx i) * ((wy j : ℂ) * zy j * fn j)‖ ≤
      ‖∑ i ∈ s, (wx i : ℂ) * zx i‖ := by
  have hfac :
      (∑ i ∈ s, ∑ j ∈ t, ((wx i : ℂ) * zx i) * ((wy j : ℂ) * zy j * fn j)) =
      (∑ i ∈ s, ((wx i : ℂ) * zx i)) * (∑ j ∈ t, ((wy j : ℂ) * zy j * fn j)) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  calc
    _ ≤ ∑ j ∈ t, ‖((wy j : ℂ) * zy j * fn j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ t, wy j := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy0 j hj)]
      exact (mul_le_of_le_one_right (mul_nonneg (hy0 j hj) (norm_nonneg _)) (hfn j hj)).trans
        (mul_le_of_le_one_right (hy0 j hj) (hzy j hj))
    _ = 1 := hy1
theorem tendsto_zero_of_coordinate_deletion_bound
    (F : Filter ℕ) (N : ℕ → ℕ) (h inf : (n : ℕ) → Fin (N n) → ℝ)
    (hh0 : ∀ n i, 0 ≤ h n i) (hh1 : ∀ n i, h n i ≤ 1)
    (hi0 : ∀ n i, 0 ≤ inf n i)
    (hescape : Tendsto (fun n => ∑ i, h n i) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ i, inf n i) ≤ B)
    (M : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n (u : Finset (Fin (N n))), ‖M n‖ ≤
      C * Real.sqrt (∑ i ∈ u, inf n i) + Real.exp (-(∑ i ∈ u, h n i))) :
    Tendsto M F (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun tol htol => ?_
  have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have he := Metric.tendsto_nhds.1 hexp (tol / 2) (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  let t := max 0 T
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht : Real.exp (-t) < tol / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (Real.exp_pos _).le] using hT t (le_max_right _ _)
  let q := tol / (2 * (C + 1))
  have hq : 0 < q := div_pos htol (by positivity)
  have hqC : C * q ≤ tol / 2 := by
    calc
      _ ≤ (C + 1) * q := mul_le_mul_of_nonneg_right (by linarith) hq.le
      _ = tol / 2 := by
        dsimp [q]
        field_simp
  filter_upwards [eventually_exists_coordinate_deletion_of_tendsto_atTop F N h inf
    hh0 hh1 hi0 hescape B hbudget t (q ^ 2) ht0 (sq_pos_of_pos hq)] with n hn
  obtain ⟨u, hu₁, hu₂⟩ := hn
  rw [dist_zero_right]
  refine (hbound n u).trans_lt ?_
  have hsu : Real.sqrt (∑ i ∈ u, inf n i) ≤ q := by
    rw [← Real.sqrt_sq hq.le]
    exact Real.sqrt_le_sqrt hu₂
  have h₁ := (mul_le_mul_of_nonneg_left hsu hC).trans hqC
  have h₂ : Real.exp (-(∑ i ∈ u, h n i)) < tol / 2 :=
    (Real.exp_le_exp.mpr (neg_le_neg hu₁)).trans_lt ht
  linarith
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem norm_tensor_phase_test_off_deleted_le {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S]
    (u : Finset I) (w : I → S → ℝ) (z : I → S → ℂ)
    (fn : ({i : I // i ∉ u} → S) → ℂ)
    (h0 : ∀ i j, 0 ≤ w i j) (h1 : ∀ i, ∑ j, w i j = 1)
    (hz : ∀ i j, ‖z i j‖ ≤ 1) (hfn : ∀ y, ‖fn y‖ ≤ 1) :
    ‖∑ x : I → S, (∏ i, (w i (x i) : ℂ) * z i (x i)) * fn (fun i => x i)‖ ≤
      Real.exp (-(∑ i ∈ u, (1 - ‖∑ a : S, (w i a : ℂ) * z i a‖))) := by
  classical
  let X := {i : I // i ∈ u} → S
  let Y := {i : I // i ∉ u} → S
  let wx (x : X) := ∏ i : {i : I // i ∈ u}, w i (x i)
  let wy (y : Y) := ∏ i : {i : I // i ∉ u}, w i (y i)
  let zx (x : X) := ∏ i : {i : I // i ∈ u}, z i (x i)
  let zy (y : Y) := ∏ i : {i : I // i ∉ u}, z i (y i)
  let e : (I → S) ≃ X × Y := Equiv.piEquivPiSubtypeProd (· ∈ u) (fun _ => S)
  have hsplit :
      (∑ x : I → S, (∏ i, (w i (x i) : ℂ) * z i (x i)) * fn (fun i => x i)) =
        ∑ p : X × Y, ((wx p.1 : ℂ) * zx p.1) * ((wy p.2 : ℂ) * zy p.2 * fn p.2) := by
    apply Fintype.sum_equiv e
    intro x
    change (∏ i, (w i (x i) : ℂ) * z i (x i)) * fn (fun i => x i) =
      ((wx (fun i => x i) : ℂ) * zx (fun i => x i)) *
        ((wy (fun i => x i) : ℂ) * zy (fun i => x i) * fn (fun i => x i))
    dsimp [wx, wy, zx, zy]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← mul_assoc]
    congr 1
    let f (i : I) := (w i (x i) : ℂ) * z i (x i)
    have hcompl : (∏ i : {i : I // i ∉ u}, f i) = ∏ i ∈ uᶜ, f i :=
      (Finset.prod_subtype (uᶜ) (fun i => Finset.mem_compl) f).symm
    change (∏ i, f i) = (∏ i ∈ u.attach, f i) * ∏ i : {i : I // i ∉ u}, f i
    have hu : Disjoint u uᶜ := Finset.disjoint_left.mpr fun i hi hic => Finset.mem_compl.mp hic hi
    rw [Finset.prod_attach, hcompl, ← Finset.prod_union hu]
    simp
  have hweight0 (y : Y) : 0 ≤ wy y := Finset.prod_nonneg fun i _ => h0 i (y i)
  have hweight1 : ∑ y : Y, wy y = 1 := by
    dsimp [wy]
    rw [← Fintype.prod_sum]
    simp [h1]
  have hremain (y : Y) : ‖zy y‖ ≤ 1 := by
    dsimp [zy]
    rw [Complex.norm_prod]
    exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hz i (y i))
  rw [hsplit, Fintype.sum_prod_type]
  refine (norm_independent_phase_test_le Finset.univ Finset.univ wx wy zx zy fn
    (fun j _ => hweight0 j) hweight1 (fun j _ => hremain j) (fun j _ => hfn j)).trans ?_
  have hmean : (∑ x : X, (wx x : ℂ) * zx x) =
      ∏ i : {i : I // i ∈ u}, ∑ j : S, (w i j : ℂ) * z i j := by
    dsimp [wx, zx]
    push_cast
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : {i : I // i ∈ u}) j => (w i j : ℂ) * z i j)).symm
  rw [hmean]
  have h := norm_prod_le_exp_neg_deficit
    (Finset.univ : Finset {i : I // i ∈ u})
    (fun i => ∑ j : S, (w i j : ℂ) * z i j)
  rw [Finset.sum_subtype u (p := fun i => i ∈ u) (fun _ => Iff.rfl)
    (fun (i : I) => 1 - ‖∑ j : S, (w i j : ℂ) * z i j‖)]
  exact h
end Green17
end
section
open scoped BigOperators
namespace Green17
theorem weighted_sq_norm_sum_orthogonal {X M : Type*}
    (s : Finset X) (m : Finset M) (w : X → ℝ) (φ : M → X → ℂ)
    (horth : ∀ a ∈ m, ∀ b ∈ m, a ≠ b →
      ∑ x ∈ s, (w x : ℂ) * (φ a x * star (φ b x)) = 0) :
    ∑ x ∈ s, w x * ‖∑ a ∈ m, φ a x‖ ^ 2 =
      ∑ a ∈ m, ∑ x ∈ s, w x * ‖φ a x‖ ^ 2 := by
  classical
  have hnorm (a : ℂ) : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]; exact Complex.mul_conj' a
  have hpoint (x : X) :
      ((w x * ‖∑ a ∈ m, φ a x‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ m, ∑ b ∈ m, (w x : ℂ) * (φ a x * star (φ b x)) := by
    rw [Complex.ofReal_mul, ← hnorm, star_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum, Finset.mul_sum]
  have hcast :
      ((∑ x ∈ s, w x * ‖∑ a ∈ m, φ a x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ a ∈ m, ∑ x ∈ s, w x * ‖φ a x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc
      _ = ∑ x ∈ s, ∑ a ∈ m, ∑ b ∈ m, (w x : ℂ) * (φ a x * star (φ b x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hpoint x
      _ = ∑ a ∈ m, ∑ b ∈ m, ∑ x ∈ s, (w x : ℂ) * (φ a x * star (φ b x)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_eq_single a]
        · simp only [hnorm, Complex.ofReal_pow]
        · intro b hb hba
          exact horth a ha b hb hba.symm
        · exact fun h => (h ha).elim
  exact_mod_cast hcast
theorem weighted_sq_projection_error_le_influence {X M I : Type*} [DecidableEq I]
    (s : Finset X) (m : Finset M) (u : Finset I)
    (w : X → ℝ) (φ : M → X → ℂ) (support : M → Finset I)
    (hw : ∀ x ∈ s, 0 ≤ w x)
    (horth : ∀ a ∈ m, ∀ b ∈ m, a ≠ b →
      ∑ x ∈ s, (w x : ℂ) * (φ a x * star (φ b x)) = 0) :
    ∑ x ∈ s, w x * ‖(∑ a ∈ m, φ a x) -
        ∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a x‖ ^ 2 ≤
      ∑ i ∈ u, ∑ a ∈ m, if i ∈ support a then
        ∑ x ∈ s, w x * ‖φ a x‖ ^ 2 else 0 := by
  classical
  let lost := m.filter (fun a => ¬Disjoint u (support a))
  let mass (a : M) := ∑ x ∈ s, w x * ‖φ a x‖ ^ 2
  have he (x : X) :
      (∑ a ∈ m, φ a x) - ∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a x =
        ∑ a ∈ lost, φ a x := by
    have h := Finset.sum_filter_add_sum_filter_not m (fun a => Disjoint u (support a))
      (fun a => φ a x)
    rw [← h]
    exact add_sub_cancel_left _ _
  simp only [he]
  rw [weighted_sq_norm_sum_orthogonal s lost w φ
    (fun a ha b hb hne => horth a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)]
  change (∑ a ∈ lost, mass a) ≤ ∑ i ∈ u, ∑ a ∈ m, if i ∈ support a then mass a else 0
  rw [show (∑ i ∈ u, ∑ a ∈ m, if i ∈ support a then mass a else 0) =
      ∑ a ∈ m, ∑ i ∈ u, if i ∈ support a then mass a else 0 from Finset.sum_comm]
  rw [Finset.sum_filter]
  have hm (a : M) : 0 ≤ mass a :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  apply Finset.sum_le_sum
  intro a ha
  by_cases hd : Disjoint u (support a)
  · simp only [not_true_eq_false, hd, ite_false]
    exact Finset.sum_nonneg (fun i hi => by split <;> simp_all)
  · simp only [hd, not_false_eq_true, ite_true]
    rw [Finset.disjoint_left] at hd
    push Not at hd
    obtain ⟨i, hi, his⟩ := hd
    have hsingle := Finset.single_le_sum (s := u)
      (f := fun j => if j ∈ support a then mass a else 0)
      (fun j hj => by split <;> simp_all [hm a]) hi
    simpa [his] using hsingle
theorem norm_weighted_phase_test_sub_le_sqrt {X : Type*}
    (s : Finset X) (w d : X → ℝ) (phase f g : X → ℂ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (hp : ∀ x ∈ s, ‖phase x‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hLip : ∀ x ∈ s, ‖f x - g x‖ ≤ C * d x) :
    ‖(∑ x ∈ s, ((w x : ℂ) * phase x) * f x) -
        ∑ x ∈ s, ((w x : ℂ) * phase x) * g x‖ ≤
      C * Real.sqrt (∑ x ∈ s, w x * (d x) ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hwsq (x : X) (hx : x ∈ s) : (Real.sqrt (w x)) ^ 2 = w x :=
    Real.sq_sqrt (hw x hx)
  have h1 : (∑ x ∈ s, Real.sqrt (w x) * (Real.sqrt (w x) * d x)) =
      ∑ x ∈ s, w x * d x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← mul_assoc, ← pow_two, hwsq x hx]
  have h2 : (∑ x ∈ s, (Real.sqrt (w x) * d x) ^ 2) =
      ∑ x ∈ s, w x * (d x) ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_pow, hwsq x hx]
  have h3 : (∑ x ∈ s, (Real.sqrt (w x)) ^ 2) = 1 := by
    rw [← hs]
    exact Finset.sum_congr rfl hwsq
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * d x)
  rw [h1, h2, h3, Real.sqrt_one, one_mul] at hcs
  calc
    _ ≤ ∑ x ∈ s, ‖((w x : ℂ) * phase x) * (f x - g x)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w x * (C * d x) := by
      apply Finset.sum_le_sum
      intro x hx
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x hx)]
      calc
        _ ≤ w x * ‖f x - g x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw x hx) (hp x hx)) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLip x hx) (hw x hx)
    _ = C * ∑ x ∈ s, w x * d x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs hC
theorem sum_avoiding_modes_eq_of_eq_off_deleted {I S M : Type*} [DecidableEq I]
    (m : Finset M) (u : Finset I) (support : M → Finset I)
    (φ : M → (I → S) → ℂ)
    (hmode : ∀ a ∈ m, ∀ x y, (∀ i ∈ support a, x i = y i) → φ a x = φ a y)
    (x y : I → S) (hxy : ∀ i ∉ u, x i = y i) :
    (∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a x) =
      ∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a y := by
  classical
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨ham, hdis⟩ := Finset.mem_filter.mp ha
  apply hmode a ham x y
  intro i hi
  exact hxy i (fun hui => (Finset.disjoint_left.mp hdis) hui hi)
theorem sum_coordinate_influence_eq {I M : Type*} [DecidableEq I] [Fintype I]
    (m : Finset M) (support : M → Finset I) (mass : M → ℝ) :
    (∑ i : I, ∑ a ∈ m, if i ∈ support a then mass a else 0) =
      ∑ a ∈ m, (support a).card * mass a := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]
theorem sum_coordinate_influence_le_of_degree {I M : Type*} [DecidableEq I] [Fintype I]
    (m : Finset M) (support : M → Finset I) (mass : M → ℝ) (D : ℕ)
    (hm : ∀ a ∈ m, 0 ≤ mass a) (hD : ∀ a ∈ m, (support a).card ≤ D) :
    (∑ i : I, ∑ a ∈ m, if i ∈ support a then mass a else 0) ≤
      D * (∑ a ∈ m, mass a) := by
  rw [sum_coordinate_influence_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD a ha)) (hm a ha)
end Green17
end
section
open Filter
open scoped BigOperators Topology
namespace Green17
noncomputable def coordinateProductWeight {I S : Type*} [Fintype I]
    (w : I → S → ℝ) (x : I → S) : ℝ :=
  ∏ i, w i (x i)
noncomputable def coordinateProductPhase {I S : Type*} [Fintype I]
    (z : I → S → ℂ) (x : I → S) : ℂ :=
  ∏ i, z i (x i)
noncomputable def mixedCoordinateInfluence {I S J M : Type*}
    [Fintype I] [Fintype S] [Fintype J] [DecidableEq I]
    (w : I → S → ℝ) (m : J → Finset M)
    (φ : J → M → (I → S) → ℂ) (support : J → M → Finset I) (i : I) : ℝ :=
  ∑ j, ∑ a ∈ m j, if i ∈ support j a then
    ∑ x : I → S, coordinateProductWeight w x * ‖φ j a x‖ ^ 2 else 0
noncomputable def tensorMixedMoment {I S J M : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (z : I → S → ℂ) (m : J → Finset M)
    (φ : J → M → (I → S) → ℂ) (G : (J → ℂ) → ℂ) : ℂ :=
  ∑ x : I → S, ((coordinateProductWeight w x : ℂ) * coordinateProductPhase z x) *
    G (fun j => ∑ a ∈ m j, φ j a x)
theorem norm_tensor_mixed_moment_le_deleted {I S J M : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S] [Fintype J]
    (w : I → S → ℝ) (z : I → S → ℂ) (m : J → Finset M)
    (φ : J → M → (I → S) → ℂ) (support : J → M → Finset I) (u : Finset I)
    (G : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw0 : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hz : ∀ i s, ‖z i s‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ 1)
    (hLip : ∀ a b, ‖G a - G b‖ ≤ C * Real.sqrt (∑ j, ‖a j - b j‖ ^ 2))
    (horth : ∀ j a, a ∈ m j → ∀ b, b ∈ m j → a ≠ b →
      ∑ x : I → S, (coordinateProductWeight w x : ℂ) *
        (φ j a x * star (φ j b x)) = 0)
    (hmode : ∀ j a, a ∈ m j → ∀ x y : I → S,
      (∀ i ∈ support j a, x i = y i) → φ j a x = φ j a y) :
    ‖tensorMixedMoment w z m φ G‖ ≤
      C * Real.sqrt (∑ i ∈ u, mixedCoordinateInfluence w m φ support i) +
      Real.exp (-(∑ i ∈ u, (1 - ‖∑ s, (w i s : ℂ) * z i s‖))) := by
  classical
  let W := coordinateProductWeight w
  let Z := coordinateProductPhase z
  let X := I → S
  let Y := {i : I // i ∉ u} → S
  let orig (x : X) (j : J) := ∑ a ∈ m j, φ j a x
  let proj (x : X) (j : J) := ∑ a ∈ (m j).filter (fun a => Disjoint u (support j a)), φ j a x
  let extend (y : Y) (i : I) := if h : i ∉ u then y ⟨i, h⟩ else Classical.choice ‹Nonempty S›
  let Psi (y : Y) := G (proj (extend y))
  let d (x : X) := Real.sqrt (∑ j, ‖orig x j - proj x j‖ ^ 2)
  let Iu := ∑ i ∈ u, mixedCoordinateInfluence w m φ support i
  have hw0' (x : X) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw0 i (x i)
  have hw1' : ∑ x : X, W x = 1 := by
    dsimp [W, coordinateProductWeight]
    rw [← Fintype.prod_sum]
    simp [hw1]
  have hZ (x : X) : ‖Z x‖ ≤ 1 := by
    dsimp [Z, coordinateProductPhase]
    rw [Complex.norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hz i (x i))
  have hL := norm_weighted_phase_test_sub_le_sqrt
    (Finset.univ : Finset X) W d Z (fun x => G (orig x)) (fun x => G (proj x))
    (fun x _ => hw0' x) hw1' (fun x _ => hZ x) C hC (fun x _ => hLip _ _)
  have hsumD : (∑ x : X, W x * (d x) ^ 2) ≤ Iu := by
    have hpoint (x : X) : (d x) ^ 2 = ∑ j, ‖orig x j - proj x j‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hpoint, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j, ∑ i ∈ u, ∑ a ∈ m j, if i ∈ support j a then
        ∑ x : X, W x * ‖φ j a x‖ ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        exact weighted_sq_projection_error_le_influence
          Finset.univ (m j) u W (φ j) (support j)
          (fun x _ => hw0' x) (fun a ha b hb hne => horth j a ha b hb hne)
      _ = Iu := by unfold Iu mixedCoordinateInfluence; apply Finset.sum_comm
  have hind (x : X) (j : J) : proj (extend (fun i => x i)) j = proj x j := by
    apply sum_avoiding_modes_eq_of_eq_off_deleted (m j) u (support j) (φ j)
      (fun a ha x y hxy => hmode j a ha x y hxy)
    intro i hi
    simp [extend, hi]
  have htest (x : X) : Psi (fun i => x i) = G (proj x) := by
    unfold Psi
    exact congrArg G (funext (hind x))
  let T := ∑ x : X, ((W x : ℂ) * Z x) * G (proj x)
  have hT : ‖T‖ ≤ Real.exp (-(∑ i ∈ u, (1 - ‖∑ s, (w i s : ℂ) * z i s‖))) := by
    have ht := norm_tensor_phase_test_off_deleted_le u w z Psi hw0 hw1 hz (fun _ => hG _)
    simp_rw [htest, Finset.prod_mul_distrib] at ht
    exact_mod_cast ht
  have hjoin :
      tensorMixedMoment w z m φ G =
        (tensorMixedMoment w z m φ G - T) + T := (sub_add_cancel _ _).symm
  nth_rw 1 [hjoin]
  exact (norm_add_le _ _).trans (add_le_add
    (hL.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsumD) hC)) hT)
theorem mixed_coordinate_influence_budget {I S J M : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [Fintype J]
    (w : I → S → ℝ) (m : J → Finset M) (φ : J → M → (I → S) → ℂ)
    (support : J → M → Finset I) (D : ℕ)
    (hw0 : ∀ i s, 0 ≤ w i s)
    (hD : ∀ j a, a ∈ m j → (support j a).card ≤ D) :
    (∑ i, mixedCoordinateInfluence w m φ support i) ≤
      (D : ℝ) * ∑ j, ∑ a ∈ m j, ∑ x : I → S,
        coordinateProductWeight w x * ‖φ j a x‖ ^ 2 := by
  unfold mixedCoordinateInfluence
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact sum_coordinate_influence_le_of_degree (m j) (support j)
    (fun a => ∑ x : I → S, coordinateProductWeight w x * ‖φ j a x‖ ^ 2)
    D (fun a _ => Finset.sum_nonneg fun x _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => hw0 i (x i)) (sq_nonneg _)) (hD j)
theorem tensor_mixed_moment_tendsto_zero
    {S J M : Type*} [Fintype S] [Nonempty S] [Fintype J]
    (F : Filter ℕ) (N : ℕ → ℕ)
    (w : (n : ℕ) → Fin (N n) → S → ℝ) (z : (n : ℕ) → Fin (N n) → S → ℂ)
    (m : ℕ → J → Finset M) (φ : (n : ℕ) → J → M → (Fin (N n) → S) → ℂ)
    (support : (n : ℕ) → J → M → Finset (Fin (N n)))
    (G : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw0 : ∀ n i s, 0 ≤ w n i s) (hw1 : ∀ n i, ∑ s, w n i s = 1)
    (hz : ∀ n i s, ‖z n i s‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ 1)
    (hLip : ∀ a b, ‖G a - G b‖ ≤ C * Real.sqrt (∑ j, ‖a j - b j‖ ^ 2))
    (horth : ∀ n j a, a ∈ m n j → ∀ b, b ∈ m n j → a ≠ b →
      ∑ x : Fin (N n) → S, (coordinateProductWeight (w n) x : ℂ) *
        (φ n j a x * star (φ n j b x)) = 0)
    (hmode : ∀ n j a, a ∈ m n j → ∀ x y : Fin (N n) → S,
      (∀ i ∈ support n j a, x i = y i) → φ n j a x = φ n j a y)
    (hescape : Tendsto (fun n => ∑ i, (1 - ‖∑ s, (w n i s : ℂ) * z n i s‖)) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ i, mixedCoordinateInfluence (w n) (m n)
      (φ n) (support n) i) ≤ B) :
    Tendsto (fun n => tensorMixedMoment (w n) (z n) (m n) (φ n) G) F (𝓝 0) := by
  let d (n : ℕ) (i : Fin (N n)) := 1 - ‖∑ s, (w n i s : ℂ) * z n i s‖
  let infl (n : ℕ) := mixedCoordinateInfluence (w n) (m n) (φ n) (support n)
  have hd0 (n : ℕ) (i : Fin (N n)) : 0 ≤ d n i := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ s, ‖(w n i s : ℂ) * z n i s‖ := norm_sum_le _ _
      _ ≤ ∑ s, w n i s := by
        apply Finset.sum_le_sum
        intro s hs
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 n i s)]
        exact mul_le_of_le_one_right (hw0 n i s) (hz n i s)
      _ = 1 := hw1 n i
  have hd1 (n : ℕ) (i : Fin (N n)) : d n i ≤ 1 :=
    sub_le_self _ (norm_nonneg _)
  have hinfl (n : ℕ) (i : Fin (N n)) : 0 ≤ infl n i := by
    unfold infl mixedCoordinateInfluence
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro a ha
    split
    · exact Finset.sum_nonneg fun x _ => mul_nonneg
        (Finset.prod_nonneg fun k _ => hw0 n k (x k)) (sq_nonneg _)
    · exact le_refl 0
  exact tendsto_zero_of_coordinate_deletion_bound F N d infl hd0 hd1 hinfl hescape B hbudget
    _ C hC (fun n u => norm_tensor_mixed_moment_le_deleted
      (w n) (z n) (m n) (φ n) (support n) u G C hC (hw0 n) (hw1 n) (hz n)
      hG hLip (horth n) (hmode n))
end Green17
end
section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Green17.PhaseHaar
variable {G S : Type*} [AddCommGroup G] [Countable G] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]
omit [Countable G] in
theorem nonresonant_deficit_tendsto (U : Ultrafilter ℕ)
    (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d}) (a : Fin 3 → G) (ha : a ∉ phaseResonance F D) :
    Tendsto (fun n => ∑ i : Fin (N n),
      (1 - ‖∑ d : D, (μ.real {d} : ℂ) * (AddCircle.toCircle (atomArray F D a d n i) : ℂ)‖))
      (U : Filter ℕ) atTop := by
  classical
  have hsome : ∃ d : D, atomArray F D a d ≠ 0 := by
    by_contra! hh
    apply ha
    exact funext hh
  obtain ⟨d,hd⟩ := hsome
  have hout : atomArray F D a d ∉ boundedPhaseSubgroup N U := fun h =>
    hd (hK _ (K.sum_mem fun j _ => hF (a j) (d.val j)) h)
  have hzero : atomArray F D a o = 0 := by simp [atomArray,ho]
  let c := 8 * μ.real {o} * μ.real {d}
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) (hμ o)) (hμ d)
  apply tendsto_atTop.2
  intro M
  have hh := (tendsto_atTop.1 (energy_tendsto_atTop_of_not_bounded U _ hout)) (M/c)
  filter_upwards [hh] with n hn
  have hl (i : Fin (N n)) :
      c * ‖atomArray F D a d n i‖ ^ 2 ≤
      1 - ‖∑ e : D, (μ.real {e} : ℂ) * (AddCircle.toCircle (atomArray F D a e n i) : ℂ)‖ := by
    have hz : atomArray F D a o n i = 0 := by rw [hzero]; rfl
    have ht := anchored_circle_energy_le_deficit Finset.univ (fun e : D => μ.real {e})
      (fun e => atomArray F D a e n i) (fun _ _ => measureReal_nonneg) (by simp)
      (Finset.mem_univ o) (Finset.mem_univ d) hz
    dsimp [c]
    linarith only [ht]
  calc
    M ≤ c * scalarPhaseEnergy (atomArray F D a d) n := by
      simpa only [mul_comm] using (div_le_iff₀ hc).mp hn
    _ = ∑ i, c * ‖atomArray F D a d n i‖ ^ 2 :=
      Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hl i
omit [Countable G] in
theorem empirical_nonresonant_mixed_tendsto {J M : Type*} [Fintype J]
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d}) (a : Fin 3 → G) (ha : a ∉ phaseResonance F D)
    (m : ℕ → J → Finset M) (φ : (n : ℕ) → J → M → (Fin (N n) → D) → ℂ)
    (support : (n : ℕ) → J → M → Finset (Fin (N n)))
    (T : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ v, ‖T v‖ ≤ 1)
    (hLip : ∀ x y, ‖T x - T y‖ ≤ C * Real.sqrt (∑ j, ‖x j - y j‖ ^ 2))
    (horth : ∀ n j b, b ∈ m n j → ∀ c, c ∈ m n j → b ≠ c →
      ∑ x : Fin (N n) → D, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
        (φ n j b x * star (φ n j c x)) = 0)
    (hmode : ∀ n j b, b ∈ m n j → ∀ x y : Fin (N n) → D,
      (∀ i ∈ support n j b, x i = y i) → φ n j b x = φ n j b y)
    (B : ℝ) (hbudget : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
      (fun _ d => μ.real {d}) (m n) (φ n) (support n) i) ≤ B) :
    Tendsto (fun n => tensorMixedMoment (fun _ d => μ.real {d})
      (fun i d => AddCircle.toCircle (atomArray F D a d n i)) (m n) (φ n) T)
      (U : Filter ℕ) (𝓝 0) := by
  let : Nonempty D := ⟨o⟩
  exact tensor_mixed_moment_tendsto_zero _ N (fun _ _ d => μ.real {d})
    (fun n i d => AddCircle.toCircle (atomArray F D a d n i)) m φ support T C hC
    (fun _ _ _ => measureReal_nonneg) (fun _ _ => by simp)
    (fun n i d => (Circle.norm_coe (AddCircle.toCircle (atomArray F D a d n i))).le) hT hLip horth hmode
    (nonresonant_deficit_tendsto F D μ U K hK hF o ho hμ a ha) B hbudget
omit [Countable G] in
theorem mixedMoment_eq_empirical_integral {J M : Type*} (n : ℕ) (a : Fin 3 → G)
    (m : J → Finset M) (φ : J → M → (Fin (N n) → D) → ℂ)
    (T : (J → ℂ) → ℂ) :
    tensorMixedMoment (fun _ d => μ.real {d})
      (fun i d => AddCircle.toCircle (atomArray F D a d n i)) m φ T =
    ∫ x : Fin (N n) → D, (AddCircle.toCircle ((wordPhase F D n x).val a) : ℂ) *
      T (fun j => ∑ b ∈ m j, φ j b x) ∂(Measure.pi fun _ => μ) := by
  rw [integral_fintype Integrable.of_finite]
  unfold tensorMixedMoment
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hμx : (Measure.pi fun _ => μ).real {x} = coordinateProductWeight (fun _ d => μ.real {d}) x := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  rw [hμx,wordPhase_character]
  simp [coordinateProductPhase,Complex.real_smul,mul_assoc]
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped BigOperators Topology NNReal
namespace Green17.PhaseHaar
variable {G S J : Type*} [AddCommGroup G] [Countable G] [Fintype J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]
noncomputable def empiricalPhaseFeatures
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (n : ℕ) :
    ProbabilityMeasure (phaseDual (phaseResonance F D) × (J → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => μ).map (fun x => (wordPhase F D n x,y n x)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩
omit [Countable G] in
theorem empiricalPhaseFeatures_mixed
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (n : ℕ) (a : Fin 3 → G)
    (g : (J → ℂ) →ᵇ ℝ) :
    (∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1 ∂(empiricalPhaseFeatures F D μ y n).val) =
    ∫ x : Fin (N n) → D, (AddCircle.toCircle ((wordPhase F D n x).val a) : ℂ) * (g (y n x) : ℂ)
      ∂(Measure.pi fun _ => μ) := by
  have h : Measurable (fun z : phaseDual (phaseResonance F D) × (J → ℂ) =>
      g z.2 • phaseTest (phaseResonance F D) a z.1) :=
    (g.continuous.measurable.comp measurable_snd).smul
      ((phaseTest (phaseResonance F D) a).continuous.measurable.comp measurable_fst)
  change (∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1
    ∂((Measure.pi fun _ => μ).map (fun x => (wordPhase F D n x,y n x)))) = _
  rw [integral_map (measurable_of_finite _).aemeasurable h.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.real_smul,mul_comm]
private theorem dist_le_sqrt_sum {J : Type*} [Fintype J] (x y : J → ℂ) :
    dist x y ≤ Real.sqrt (∑ j, ‖x j - y j‖ ^ 2) := by
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
  intro j
  rw [dist_eq_norm,Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖x k-y k‖) (Finset.mem_univ j)
omit [Countable G] in
theorem empiricalPhaseFeatures_finite_mixed_zero {M : Type*}
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (m : ℕ → J → Finset M) (φ : (n : ℕ) → J → M → (Fin (N n) → D) → ℂ)
    (support : (n : ℕ) → J → M → Finset (Fin (N n)))
    (horth : ∀ n j b, b ∈ m n j → ∀ c, c ∈ m n j → b ≠ c →
      ∑ x : Fin (N n) → D, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
        (φ n j b x * star (φ n j c x)) = 0)
    (hmode : ∀ n j b, b ∈ m n j → ∀ x y : Fin (N n) → D,
      (∀ i ∈ support n j b, x i = y i) → φ n j b x = φ n j b y)
    (B : ℝ) (hbudget : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
      (fun _ d => μ.real {d}) (m n) (φ n) (support n) i) ≤ B)
    (a : Fin 3 → G) (ha : a ∉ phaseResonance F D)
    (g : (J → ℂ) →ᵇ ℝ) (L : ℝ≥0) (hg : LipschitzWith L g) :
    Tendsto (fun n => ∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1
      ∂(empiricalPhaseFeatures F D μ (fun n x j => ∑ b ∈ m n j, φ n j b x) n).val)
      (U : Filter ℕ) (𝓝 0) := by
  let b := max 1 ‖g‖
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T (x : J → ℂ) : ℂ := (b⁻¹ : ℝ) * (g x : ℂ)
  have hT (x : J → ℂ) : ‖T x‖ ≤ 1 := by
    rw [show T x = ((b⁻¹ : ℝ) : ℂ) * (g x : ℂ) from rfl,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_coe_le_norm g x).trans (le_max_right _ _))
      (inv_nonneg.mpr hb.le)).trans_eq (inv_mul_cancel₀ hb.ne')
  have hLip (x y : J → ℂ) :
      ‖T x - T y‖ ≤ (b⁻¹ * L) * Real.sqrt (∑ j, ‖x j - y j‖ ^ 2) := by
    change ‖((b⁻¹ : ℝ) : ℂ) * (g x : ℂ) - ((b⁻¹ : ℝ) : ℂ) * (g y : ℂ)‖ ≤ _
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hg.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (dist_le_sqrt_sum x y) L.coe_nonneg))
        (inv_nonneg.mpr hb.le)
  have h := empirical_nonresonant_mixed_tendsto F D μ U K hK hF o ho hμ a ha
    m φ support T (b⁻¹ * L) (mul_nonneg (inv_nonneg.mpr hb.le) L.coe_nonneg)
    hT hLip horth hmode B hbudget
  simp_rw [mixedMoment_eq_empirical_integral] at h
  have h' := (tendsto_const_nhds (x := (b : ℂ)) (f := (U : Filter ℕ))).mul h
  rw [mul_zero] at h'
  apply h'.congr'
  apply Eventually.of_forall
  intro n
  let f (x : Fin (N n) → D) : ℂ := AddCircle.toCircle ((wordPhase F D n x).val a)
  let y (x : Fin (N n) → D) (j : J) := ∑ k ∈ m n j, φ n j k x
  change (b : ℂ) * (∫ x, f x * T (y x) ∂(Measure.pi fun _ => μ)) = _
  refine Eq.trans (integral_const_mul (μ := Measure.pi fun _ => μ) (b : ℂ) _).symm ?_
  refine Eq.trans ?_ (empiricalPhaseFeatures_mixed F D μ (fun n x j => ∑ k ∈ m n j, φ n j k x) n a g).symm
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (b : ℂ) * (f x * (((b⁻¹ : ℝ) : ℂ) * (g (y x) : ℂ))) = f x * (g (y x) : ℂ)
  rw [Complex.ofReal_inv]
  calc
    _ = (b : ℂ) * (b : ℂ)⁻¹ * (f x * (g (y x) : ℂ)) := by ring
    _ = _ := by simp [hb.ne']
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped BigOperators Topology NNReal
namespace Green17.PhaseHaar
variable {G S J : Type*} [AddCommGroup G] [Countable G] [Fintype J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]
variable (g : (J → ℂ) →ᵇ ℝ)
noncomputable def empiricalMixedMoment
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (a : Fin 3 → G) (n : ℕ) : ℂ :=
  ∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1 ∂(empiricalPhaseFeatures F D μ y n).val
omit [Countable G] in
private theorem norm_mix_sub_le (L : ℝ≥0) (hL : LipschitzWith L g)
    (y z : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (a : Fin 3 → G) (n : ℕ) :
    ‖empiricalMixedMoment F D μ g y a n - empiricalMixedMoment F D μ g z a n‖ ≤
      (L : ℝ) * (∫ x : Fin (N n) → D, dist (y n x) (z n x) ∂(Measure.pi fun _ => μ)) := by
  unfold empiricalMixedMoment
  rw [empiricalPhaseFeatures_mixed,empiricalPhaseFeatures_mixed,← integral_sub Integrable.of_finite Integrable.of_finite]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro x
  let c : ℂ := AddCircle.toCircle ((wordPhase F D n x).val a)
  change ‖c * (g (y n x) : ℂ) - c * (g (z n x) : ℂ)‖ ≤ _
  rw [← mul_sub,norm_mul,show ‖c‖ = 1 from Circle.norm_coe _,one_mul,← Complex.ofReal_sub,Complex.norm_real]
  exact hL.dist_le_mul _ _
omit [Countable G] in
theorem mixed_zero_of_approximation {U : Filter ℕ} (L : ℝ≥0) (hL : LipschitzWith L g)
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (a : Fin 3 → G)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ z : (n : ℕ) → (Fin (N n) → D) → (J → ℂ),
        (∀ᶠ n in U, (∫ x : Fin (N n) → D, dist (y n x) (z n x) ∂(Measure.pi fun _ => μ)) < ε) ∧
        Tendsto (empiricalMixedMoment F D μ g z a) U (𝓝 0)) :
    Tendsto (empiricalMixedMoment F D μ g y a) U (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := ε / (2 * (L + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨z,hz,ht⟩ := happrox δ hδ
  filter_upwards [hz,Metric.tendsto_nhds.1 ht (ε/2) (by positivity)] with n hn hn'
  rw [dist_zero_right] at hn' ⊢
  have hδ' : (L : ℝ) * δ ≤ ε/2 := by
    dsimp [δ]
    calc
      (L : ℝ) * (ε / (2 * (L+1))) ≤ ((L : ℝ) + 1) * (ε / (2 * (L+1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε/2 := by field_simp
  calc
    _ ≤ ‖empiricalMixedMoment F D μ g y a n - empiricalMixedMoment F D μ g z a n‖ + ‖empiricalMixedMoment F D μ g z a n‖ := norm_le_norm_sub_add _ _
    _ ≤ (L : ℝ) * δ + ‖empiricalMixedMoment F D μ g z a n‖ :=
      add_le_add_left ((norm_mix_sub_le F D μ g L hL y z a n).trans
        (mul_le_mul_of_nonneg_left hn.le L.coe_nonneg)) _
    _ < ε := by linarith
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped BigOperators Topology NNReal
namespace Green17.PhaseHaar
variable {G S J M : Type*} [AddCommGroup G] [Countable G] [Fintype J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]
structure FeatureModes (U : Ultrafilter ℕ) (N : ℕ → ℕ) {X : Type*}
    [Fintype X] [MeasurableSpace X] (μ : Measure X) (J M : Type*) [Fintype J] where
  m : ℕ → J → Finset M
  f : (n : ℕ) → J → M → (Fin (N n) → X) → ℂ
  support : (n : ℕ) → J → M → Finset (Fin (N n))
  orth : ∀ n j b, b ∈ m n j → ∀ c, c ∈ m n j → b ≠ c →
    ∑ x : Fin (N n) → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
      (f n j b x * star (f n j c x)) = 0
  depends : ∀ n j b, b ∈ m n j → ∀ x y : Fin (N n) → X,
    (∀ i ∈ support n j b, x i = y i) → f n j b x = f n j b y
  bound : ℝ
  eventually_influence_le : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
    (fun _ d => μ.real {d}) (m n) (f n) (support n) i) ≤ bound
noncomputable def FeatureModes.eval {U : Ultrafilter ℕ} {N : ℕ → ℕ} {X : Type*}
    [Fintype X] [MeasurableSpace X] {μ : Measure X} (M₀ : FeatureModes U N μ J M)
    (n : ℕ) (x : Fin (N n) → X) (j : J) : ℂ :=
  ∑ b ∈ M₀.m n j, M₀.f n j b x
theorem empiricalPhaseFeatures_tight_independent
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ))
    (ξ : ProbabilityMeasure (phaseDual (phaseResonance F D) × (J → ℂ)))
    (hξ : Tendsto (empiricalPhaseFeatures F D μ y) (U : Filter ℕ) (𝓝 ξ))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ A : FeatureModes U N μ J M,
      ∀ᶠ n in (U : Filter ℕ),
        (∫ x : Fin (N n) → D, dist (y n x) (A.eval n x) ∂(Measure.pi fun _ => μ)) < ε) :
    ξ.val = (phaseHaar (phaseResonance F D)).prod (ξ.val.map Prod.snd) := by
  apply phaseMixed_lipschitz_limit_independent (phaseResonance F D) _ ξ hξ
  intro a ha g hg
  obtain ⟨L,hL⟩ := hg
  apply mixed_zero_of_approximation F D μ g L hL y a
  intro ε hε
  obtain ⟨A,hA⟩ := happrox ε hε
  refine ⟨A.eval,hA,?_⟩
  exact empiricalPhaseFeatures_finite_mixed_zero F D μ U K hK hF o ho hμ
    A.m A.f A.support A.orth A.depends A.bound A.eventually_influence_le a ha g L hL
end Green17.PhaseHaar
end
section
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17 MeasureTheory Filter
open Classical
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
theorem finitePi_integral_eq_weight_sum {n : ℕ} (g : (Fin n → X) → ℝ) :
    (∫ x, g x ∂(Measure.pi fun _ : Fin n => μ)) =
      ∑ x, coordinateProductWeight (fun _ d => μ.real {d}) x * g x := by
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.real,Measure.pi_singleton,ENNReal.toReal_prod,smul_eq_mul]
  rfl
theorem finitePi_weight_total {n : ℕ} :
    (∑ x : Fin n → X, coordinateProductWeight (fun _ d => μ.real {d}) x) = 1 := by
  simpa using (finitePi_integral_eq_weight_sum μ (fun _ : Fin n → X => 1)).symm
omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem weighted_role_pullback {n : ℕ} (r : X → Fin 3)
    (hr : ∀ a : Fin 3, (∑ x : X, if r x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (g : (Fin n → Fin 3) → ℝ) :
    (∑ x : Fin n → X, coordinateProductWeight (fun _ d => μ.real {d}) x *
      g (fun i => r (x i))) = ∑ u, tensorWordMass ternaryNoiseWeight u * g u := by
  unfold coordinateProductWeight
  rw [product_word_role_marginal (fun (_ : Fin n) (x : X) => μ.real {x}) r g]
  simp [hr,tensorWordMass]
omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem weighted_role_pullback_complex {n : ℕ} (r : X → Fin 3)
    (hr : ∀ a : Fin 3, (∑ x : X, if r x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (g : (Fin n → Fin 3) → ℂ) :
    (∑ x : Fin n → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
      g (fun i => r (x i))) = ∑ u, (tensorWordMass ternaryNoiseWeight u : ℂ) * g u := by
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.re_ofReal_mul]
    exact weighted_role_pullback μ r hr (fun u => (g u).re)
  · simp only [Complex.im_sum,Complex.im_ofReal_mul]
    exact weighted_role_pullback μ r hr (fun u => (g u).im)
theorem complexTernaryMode_support {n : ℕ} (k x y : Fin n → Fin 3)
    (h : ∀ i ∈ Finset.univ.filter (fun i => k i ≠ 0), x i = y i) :
    complexTernaryMode k x = complexTernaryMode k y := by
  unfold complexTernaryMode ternaryWordScore
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hk : k i = 0
  · simp [hk,ternaryNoiseScore]
  · rw [h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)]
omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem pulled_normalized_modes_orthogonal {n : ℕ} (r : X → Fin 3)
    (hr : ∀ a : Fin 3, (∑ x : X, if r x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (f : (Fin n → Fin 3) → ℂ) (k l : Fin n → Fin 3) (hne : k ≠ l) :
    ∑ x : Fin n → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
      ((complexTernaryCoeff f k * complexTernaryMode k (fun i => r (x i))) *
        star (complexTernaryCoeff f l * complexTernaryMode l (fun i => r (x i)))) = 0 := by
  rw [weighted_role_pullback_complex μ r hr (fun u =>
    (complexTernaryCoeff f k * complexTernaryMode k u) *
      star (complexTernaryCoeff f l * complexTernaryMode l u))]
  have h := complexTernaryMode_orthogonal k l
  rw [if_neg hne] at h
  unfold finiteWeightedInner at h
  simp only [star_mul]
  calc
    _ = (complexTernaryCoeff f k * star (complexTernaryCoeff f l)) *
      ∑ u, (tensorWordMass ternaryNoiseWeight u : ℂ) *
        (complexTernaryMode k u * star (complexTernaryMode l u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h,mul_zero]
abbrev SpectralIndex (N : ℕ → ℕ) := (n : ℕ) × (Fin (N n) → Fin 3)
theorem ternaryDegreeProject_energy_le {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2) ≤
      ∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x‖^2 := by
  rw [ternaryProject_norm,← ternaryComplexEnergy_parseval]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem exists_ternary_projection_featureModes {J : Type*} [Fintype J]
    (U : Ultrafilter ℕ) (N : ℕ → ℕ) (r : J → X → Fin 3)
    (hr : ∀ j (a : Fin 3), (∑ x : X, if r j x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (D : ℕ) (f : ∀ n, J → (Fin (N n) → Fin 3) → ℂ) (B : ℝ)
    (hB : ∀ᶠ n in (U : Filter ℕ), (∑ j, ∑ u, tensorWordMass ternaryNoiseWeight u * ‖f n j u‖^2) ≤ B) :
    ∃ A : FeatureModes U N μ J (SpectralIndex N),
      ∀ n j x, A.eval n x j = ternaryDegreeProject D (f n j) (fun i => r j (x i)) := by
  let emb (n : ℕ) : (Fin (N n) → Fin 3) ↪ SpectralIndex N :=
    ⟨fun a => ⟨n,a⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  let pull (n : ℕ) := Function.invFun (emb n)
  have hp (n : ℕ) (k : Fin (N n) → Fin 3) : pull n (emb n k) = k :=
    Function.leftInverse_invFun (emb n).injective k
  let M (n : ℕ) (_ : J) : Finset (SpectralIndex N) :=
    (Finset.univ.filter (fun k : Fin (N n) → Fin 3 => ternaryWordDegree k ≤ D)).map (emb n)
  let V (n : ℕ) (j : J) (b : SpectralIndex N) (x : Fin (N n) → X) : ℂ :=
    complexTernaryCoeff (f n j) (pull n b) *
      complexTernaryMode (pull n b) (fun i => r j (x i))
  let S (n : ℕ) (_ : J) (b : SpectralIndex N) : Finset (Fin (N n)) :=
    Finset.univ.filter fun i => pull n b i ≠ 0
  have hev (n : ℕ) (j : J) (x : Fin (N n) → X) :
      (∑ b ∈ M n j, V n j b x) = ternaryDegreeProject D (f n j) (fun i => r j (x i)) := by
    unfold M
    rw [Finset.sum_map]
    simp only [V,hp,ternaryDegreeProject]
  have hOrth (n : ℕ) (j : J) (a : SpectralIndex N) (ha : a ∈ M n j)
      (b : SpectralIndex N) (hb : b ∈ M n j) (hne : a ≠ b) :
      ∑ x : Fin (N n) → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
        (V n j a x * star (V n j b x)) = 0 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hb
    simp only [V,hp]
    exact pulled_normalized_modes_orthogonal μ (r j) (hr j) _ _ _ (fun h => hne (congrArg (emb n) h))
  have hDep (n : ℕ) (j : J) (b : SpectralIndex N) (_ : b ∈ M n j)
      (x y : Fin (N n) → X) (ha : ∀ i ∈ S n j b, x i = y i) :
      V n j b x = V n j b y := by
    unfold V
    rw [complexTernaryMode_support _ _ _ (fun i hi => congrArg (r j) (ha i hi))]
  have hd (n : ℕ) (j : J) (b : SpectralIndex N) (hb : b ∈ M n j) :
      (S n j b).card ≤ D := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hb
    simpa only [S,hp,ternaryWordDegree] using (Finset.mem_filter.mp hk).2
  have hInfluence : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
      (fun _ d => μ.real {d}) (M n) (V n) (S n) i) ≤ (D : ℝ)*B := by
    filter_upwards [hB] with n hn
    refine (mixed_coordinate_influence_budget (fun _ d => μ.real {d}) (M n) (V n) (S n) D
      (fun _ _ => measureReal_nonneg) (hd n)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans hn
    rw [← weighted_sq_norm_sum_orthogonal Finset.univ (M n j) _ (V n j) (hOrth n j)]
    simp_rw [hev]
    rw [weighted_role_pullback μ (r j) (hr j) (fun u => ‖ternaryDegreeProject D (f n j) u‖^2)]
    exact ternaryDegreeProject_energy_le D (f n j)
  exact ⟨⟨M,V,S,hOrth,hDep,(D : ℝ)*B,hInfluence⟩,hev⟩
end Green17.PhaseHaar
end
section
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17 MeasureTheory
theorem weighted_mean_le_sqrt_second {X : Type*} [Fintype X] (w f : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) :
    (∑ x, w x*f x) ≤ Real.sqrt (∑ x, w x*(f x)^2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x*f x) (f := w) (g := fun x => w x*(f x)^2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  rw [hw1,one_mul] at h
  exact Real.le_sqrt_of_sq_le h
theorem integral_feature_dist_le_l2 {X J : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype J] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (f g : (Fin n → X) → (J → ℂ)) :
    (∫ x, dist (f x) (g x) ∂(Measure.pi fun _ : Fin n => μ)) ≤
      ∑ j : J, Real.sqrt (∑ x : Fin n → X,
        coordinateProductWeight (fun _ d => μ.real {d}) x * ‖f x j-g x j‖^2) := by
  rw [finitePi_integral_eq_weight_sum μ]
  let w (x : Fin n → X) := coordinateProductWeight (fun _ d => μ.real {d}) x
  have hw (x : Fin n → X) : 0 ≤ w x := Finset.prod_nonneg fun _ _ => measureReal_nonneg
  have hw1 : ∑ x, w x = 1 := finitePi_weight_total μ
  calc
    _ ≤ ∑ x : Fin n → X, w x * ∑ j, dist (f x j) (g x j) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      apply (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).mpr
      exact fun j => Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ j)
    _ = ∑ j, ∑ x : Fin n → X, w x * dist (f x j) (g x j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [dist_eq_norm] using weighted_mean_le_sqrt_second w
        (fun x => dist (f x j) (g x j)) hw hw1
end Green17.PhaseHaar
end
section
open scoped BigOperators
namespace Green17
theorem unit_circle_chord_le_two_pi_norm (x : AddCircle (1 : ℝ)) :
    ‖(AddCircle.toCircle x : ℂ) - 1‖ ≤ (2 * Real.pi) * ‖x‖ := by
  obtain ⟨a⟩ := x
  change ‖(AddCircle.toCircle (a : AddCircle (1 : ℝ)) : ℂ) - 1‖ ≤
    (2 * Real.pi) * ‖(a : AddCircle (1 : ℝ))‖
  let b : ℝ := a - (round a : ℝ)
  have hb : (b : AddCircle (1 : ℝ)) = a := by simp [b]
  have hnorm : ‖(a : AddCircle (1 : ℝ))‖ = |b| := by
    simp only [b, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  rw [hnorm, ← hb, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hex : Complex.exp (↑(2 * Real.pi / 1 * b) * Complex.I) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * b) : ℂ)) := by
    simp [div_one, mul_comm]
  rw [hex]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * b)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
  exact h
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def ternaryComplexSiteCoeff
    (P : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  ∑ x, (ternaryNoiseWeight x : ℂ) * P x * (ternaryNoiseScore k x : ℂ)
noncomputable def ternaryComplexWordCoeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) : ℂ :=
  ∑ x, (tensorWordMass ternaryNoiseWeight x : ℂ) * f x * (ternaryWordScore k x : ℂ)
theorem ternaryComplexWordCoeff_product {n : ℕ} (P : Fin n → Fin 3 → ℂ)
    (k : Fin n → Fin 3) :
    ternaryComplexWordCoeff (fun x => ∏ i, P i (x i)) k =
      ∏ i, ternaryComplexSiteCoeff (P i) (k i) := by
  unfold ternaryComplexWordCoeff ternaryComplexSiteCoeff
  rw [Fintype.prod_sum]
  simp only [tensorWordMass,ternaryWordScore,Complex.ofReal_prod,Finset.prod_mul_distrib]
theorem ternarySite_real_parseval (f : Fin 3 → ℝ) :
    (∑ k, (∑ x, ternaryNoiseWeight x * f x * ternaryNoiseScore k x)^2) =
      ∑ x, ternaryNoiseWeight x * (f x)^2 := by
  calc
    _ = ∑ y, ∑ x, (ternaryNoiseWeight y * f y) *
        (ternaryNoiseWeight x * f x) * ∑ k, ternaryNoiseWeight y *
          (ternaryNoiseScore k x * ternaryNoiseScore k y) * (ternaryNoiseWeight y)⁻¹ := by
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro k _
      simp [ternaryNoiseWeight]
      ring
    _ = _ := by
      have hc (x y : Fin 3) :
          (∑ k, ternaryNoiseWeight y * (ternaryNoiseScore k x * ternaryNoiseScore k y) *
            (ternaryNoiseWeight y)⁻¹) = (if x = y then 1 else 0) * (ternaryNoiseWeight y)⁻¹ := by
        rw [← Finset.sum_mul,ternaryNoiseScore_complete]
      simp only [hc]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single y]
      · simp [ternaryNoiseWeight]
        ring
      · intro x _ hxy
        simp [hxy]
      · simp
theorem ternaryComplexSite_normSq_total (P : Fin 3 → ℂ) :
    ∑ k, Complex.normSq (ternaryComplexSiteCoeff P k) =
      ∑ x, ternaryNoiseWeight x * Complex.normSq (P x) := by
  have hRe (k : Fin 3) : (ternaryComplexSiteCoeff P k).re =
      ∑ x, ternaryNoiseWeight x * (P x).re * ternaryNoiseScore k x := by
    change Complex.reAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x * (ternaryNoiseScore k x : ℂ)) = _
    rw [map_sum]
    simp [Complex.mul_re]
  have hIm (k : Fin 3) : (ternaryComplexSiteCoeff P k).im =
      ∑ x, ternaryNoiseWeight x * (P x).im * ternaryNoiseScore k x := by
    change Complex.imAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x * (ternaryNoiseScore k x : ℂ)) = _
    rw [map_sum]
    simp [Complex.mul_im,Complex.mul_re]
  simp only [Complex.normSq_apply, ← pow_two, hRe,hIm, Finset.sum_add_distrib,
    ternarySite_real_parseval, mul_add]
theorem ternaryComplexSite_active_le (P : Fin 3 → ℂ) (hP : ∀ x, ‖P x‖ = 1) (a : Fin 3) :
    (∑ k, if k ≠ 0 then Complex.normSq (ternaryComplexSiteCoeff P k) else 0) ≤
      ∑ x, ternaryNoiseWeight x * ‖P x - P a‖^2 := by
  let A := ternaryComplexSiteCoeff P 0
  have hA : A = ∑ x, (ternaryNoiseWeight x : ℂ) * P x := by
    simp [A,ternaryComplexSiteCoeff,ternaryNoiseScore]
  have H : ∀ x, Complex.normSq (P x) = 1 := by
    intro x
    rw [← Complex.sq_norm, hP x, one_pow]
  have hn : ∑ x : Fin 3, ternaryNoiseWeight x = 1 := by simp [ternaryNoiseWeight]
  have htotal : ∑ k, Complex.normSq (ternaryComplexSiteCoeff P k) = 1 := by
    simp only [ternaryComplexSite_normSq_total, H, mul_one, hn]
  have hrem : (∑ k, if k ≠ 0 then Complex.normSq (ternaryComplexSiteCoeff P k) else 0) =
      1 - Complex.normSq A := by
    rw [← htotal, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 3))]
    simp [A, Fin.sum_univ_three]
    ring
  rw [hrem]
  have hs : 0 ≤ Complex.normSq (A - P a) := Complex.normSq_nonneg _
  have hre : A.re = ∑ x, ternaryNoiseWeight x * (P x).re := by
    rw [hA]
    change Complex.reAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x) = _
    rw [map_sum]
    simp [Complex.mul_re]
  have him : A.im = ∑ x, ternaryNoiseWeight x * (P x).im := by
    rw [hA]
    change Complex.imAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x) = _
    rw [map_sum]
    simp [Complex.mul_im]
  calc
    _ ≤ 1 - Complex.normSq A + Complex.normSq (A - P a) := by linarith only [hs]
    _ = _ := by
      rw [Complex.normSq_sub, H a, Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]
      simp only [Complex.sq_norm,Complex.normSq_sub,H,Complex.mul_re,Complex.conj_re,
        Complex.conj_im, mul_sub, mul_add,Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hn, Fin.sum_univ_three]
      ring
theorem ternaryWordDegree_expectation {n : ℕ} (w : Fin n → Fin 3 → ℝ)
    (hw : ∀ i, ∑ k, w i k = 1) :
    (∑ k : Fin n → Fin 3, (ternaryWordDegree k : ℝ) * ∏ i, w i (k i)) =
      ∑ i, ∑ k, if k ≠ 0 then w i k else 0 := by
  classical
  have hdeg (k : Fin n → Fin 3) :
      (ternaryWordDegree k : ℝ) = ∑ i, if k i ≠ 0 then (1 : ℝ) else 0 := by
    unfold ternaryWordDegree
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
  simp only [hdeg, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let v (i : Fin n) (k : Fin 3) : ℝ :=
    (if i = j then (if k ≠ 0 then 1 else 0) else 1) * w i k
  have he (k : Fin n → Fin 3) :
      (if k j ≠ 0 then (1 : ℝ) else 0) * ∏ i, w i (k i) = ∏ i, v i (k i) := by
    unfold v
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single j]
    · simp
    · intro i hi
      simp [hi]
  simp only [he, ← Fintype.prod_sum]
  rw [Fintype.prod_eq_single j]
  · simp [v, ite_mul]
  · intro i hi
    simp [v,hi,hw i]
theorem ternary_product_phase_degree_tail {n : ℕ} (P : Fin n → Fin 3 → ℂ)
    (hP : ∀ i x, ‖P i x‖ = 1) (a : Fin 3) (D : ℕ) :
    (∑ k : Fin n → Fin 3, if D < ternaryWordDegree k then
      Complex.normSq (ternaryComplexWordCoeff (fun x => ∏ i, P i (x i)) k) else 0) ≤
      (∑ i, ∑ x, ternaryNoiseWeight x * ‖P i x - P i a‖^2) / ((D : ℝ)+1) := by
  classical
  let w (i : Fin n) (k : Fin 3) := Complex.normSq (ternaryComplexSiteCoeff (P i) k)
  have hw (i : Fin n) : ∑ k, w i k = 1 := by
    unfold w
    rw [ternaryComplexSite_normSq_total]
    simp [← Complex.sq_norm, hP, ternaryNoiseWeight]
  have hc (k : Fin n → Fin 3) :
      Complex.normSq (ternaryComplexWordCoeff (fun x => ∏ i, P i (x i)) k) =
        ∏ i, w i (k i) := by
    rw [ternaryComplexWordCoeff_product]
    exact map_prod Complex.normSq _ _
  refine (le_div_iff₀ (by positivity : 0 < (D : ℝ)+1)).mpr ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ k : Fin n → Fin 3, (ternaryWordDegree k : ℝ) * ∏ i, w i (k i) := by
      apply Finset.sum_le_sum
      intro k _
      have hn : 0 ≤ ∏ i, w i (k i) := Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _
      rw [hc]
      split_ifs with hk
      · rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ hn
        exact_mod_cast (Nat.succ_le_of_lt hk)
      · rw [zero_mul]
        positivity
    _ = _ := ternaryWordDegree_expectation w hw
    _ ≤ _ := Finset.sum_le_sum fun i _ => ternaryComplexSite_active_le (P i) (hP i) a
theorem ternary_circle_phase_degree_tail {n : ℕ} (A : Fin n → Fin 3 → AddCircle (1 : ℝ))
    (a : Fin 3) (ha : ∀ i, A i a = 0) (D : ℕ) :
    (∑ k : Fin n → Fin 3, if D < ternaryWordDegree k then
      Complex.normSq (ternaryComplexWordCoeff
        (fun x => ∏ i, (AddCircle.toCircle (A i (x i)) : ℂ)) k) else 0) ≤
      ((2*Real.pi)^2 * ∑ i, ∑ x, ternaryNoiseWeight x * ‖A i x‖^2) / ((D : ℝ)+1) := by
  refine (ternary_product_phase_degree_tail (fun i x => (AddCircle.toCircle (A i x) : ℂ))
      (fun _ _ => Circle.norm_coe _) a D).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Finset.mul_sum,ha]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro x _
  have h := pow_le_pow_left₀ (norm_nonneg _) (unit_circle_chord_le_two_pi_norm (A i x)) 2
  have hw : 0 ≤ ternaryNoiseWeight x := by norm_num [ternaryNoiseWeight]
  have hzero : (AddCircle.toCircle (0 : AddCircle (1 : ℝ)) : ℂ) = 1 := by
    change (AddCircle.toCircle ((0 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = 1
    rw [AddCircle.toCircle_apply_mk,Circle.coe_exp]
    simp
  simp only [hzero]
  rw [← mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left h hw
end Green17
end
section
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17 MeasureTheory Filter
open Classical
theorem complexTernaryCoeff_eq_wordCoeff {n : ℕ} (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) :
    complexTernaryCoeff f k = ternaryComplexWordCoeff f k := by
  unfold complexTernaryCoeff finiteWeightedInner ternaryComplexWordCoeff
  simp [complexTernaryMode,mul_assoc]
theorem ternaryDegreeProject_error_eq_tail {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x - ternaryDegreeProject D f x‖^2) =
      ∑ k : Fin n → Fin 3, if D < ternaryWordDegree k then Complex.normSq (ternaryComplexWordCoeff f k) else 0 := by
  let g (x : Fin n → Fin 3) := f x - ternaryDegreeProject D f x
  change (∑ x, tensorWordMass ternaryNoiseWeight x * ‖g x‖^2) = _
  rw [← ternaryComplexEnergy_parseval g]
  apply Finset.sum_congr rfl
  intro k _
  have h : complexTernaryCoeff g k = complexTernaryCoeff f k -
      complexTernaryCoeff (ternaryDegreeProject D f) k := by
    simp [complexTernaryCoeff,finiteWeightedInner,g,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [← complexTernaryCoeff_norm_sq,h]
  simp only [complexTernaryCoeff,ternaryProject_inner_mode]
  by_cases hk : ternaryWordDegree k ≤ D
  · simp [hk,not_lt_of_ge]
  · simpa only [hk,ite_false,sub_zero,lt_of_not_ge hk,ite_true,Complex.sq_norm,complexTernaryCoeff] using
      congrArg Complex.normSq (complexTernaryCoeff_eq_wordCoeff f k)
theorem ternaryCircle_phase_l2_projection_error {n : ℕ}
    (A : Fin n → Fin 3 → AddCircle (1 : ℝ)) (a : Fin 3) (ha : ∀ i, A i a = 0) (D : ℕ) :
    let P (x : Fin n → Fin 3) := ∏ i, (AddCircle.toCircle (A i (x i)) : ℂ)
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖P x-ternaryDegreeProject D P x‖^2) ≤
      ((2*Real.pi)^2 * ∑ i, ∑ x, ternaryNoiseWeight x * ‖A i x‖^2) / ((D : ℝ)+1) := by
  dsimp only
  rw [ternaryDegreeProject_error_eq_tail]
  exact ternary_circle_phase_degree_tail A a ha D
theorem mixed_phase_and_low_features_have_modes {X J : Type*} [Fintype X] [Fintype J]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : Ultrafilter ℕ) (N : ℕ → ℕ) (r : J → X → Fin 3)
    (hr : ∀ j (a : Fin 3), (∑ x : X, if r j x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (f : ∀ n, J → (Fin (N n) → Fin 3) → ℂ) (D₀ : ℕ) (B E : ℝ)
    (hB : ∀ᶠ n in (U : Filter ℕ), (∑ j, ∑ u, tensorWordMass ternaryNoiseWeight u * ‖f n j u‖^2) ≤ B)
    (hshape : ∀ᶠ n in (U : Filter ℕ), ∀ j,
      (∀ k, D₀ < ternaryWordDegree k → complexTernaryCoeff (f n j) k = 0) ∨
      ∃ (A : Fin (N n) → Fin 3 → AddCircle (1 : ℝ)) (a : Fin 3),
        (∀ i, A i a = 0) ∧
        (∑ i, ∑ x, ternaryNoiseWeight x * ‖A i x‖^2) ≤ E ∧
        f n j = fun x => ∏ i, (AddCircle.toCircle (A i (x i)) : ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : FeatureModes U N μ J (SpectralIndex N), ∀ᶠ n in (U : Filter ℕ),
      (∫ x : Fin (N n) → X, dist (fun j => f n j (fun i => r j (x i))) (Q.eval n x)
        ∂(Measure.pi fun _ => μ)) < ε := by
  let η := ε / ((Fintype.card J : ℝ)+1)
  have hη : 0 < η := by positivity
  let C := (2*Real.pi)^2 * E
  obtain ⟨d,hd⟩ := exists_nat_gt (C/η^2)
  let D := max D₀ d
  have htail : C/((D : ℝ)+1) ≤ η^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (D : ℝ)+1)).mpr
    have H := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hd
    have hh : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right D₀ d
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg η)]
  obtain ⟨Q,hQ⟩ := exists_ternary_projection_featureModes μ U N r hr D f _ hB
  refine ⟨Q,?_⟩
  filter_upwards [hshape] with n hn
  have hcoord (j : J) :
      (∑ x : Fin (N n) → X, coordinateProductWeight (fun _ d => μ.real {d}) x *
        ‖f n j (fun i => r j (x i))-Q.eval n x j‖^2) ≤ η^2 := by
    simp only [hQ]
    rw [weighted_role_pullback μ (r j) (hr j) (fun u => ‖f n j u-ternaryDegreeProject D (f n j) u‖^2)]
    rcases hn j with hlow | ⟨A,a,ha,hA,hf⟩
    · rw [ternaryDegreeProject_error_eq_tail]
      have hzero (k : Fin (N n) → Fin 3) :
          (if D < ternaryWordDegree k then Complex.normSq (ternaryComplexWordCoeff (f n j) k) else 0) = 0 := by
        split_ifs with hk
        · rw [← complexTernaryCoeff_eq_wordCoeff,hlow k ((le_max_left D₀ d).trans_lt hk)]
          exact map_zero _
        · rfl
      simpa only [hzero,Finset.sum_const_zero] using sq_nonneg η
    · rw [hf]
      refine (ternaryCircle_phase_l2_projection_error A a ha D).trans ?_
      apply le_trans _ htail
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hA (sq_nonneg _)
  apply (integral_feature_dist_le_l2 μ _ _).trans_lt
  calc
    _ ≤ ∑ _j : J, η := Finset.sum_le_sum fun j _ =>
      (Real.sqrt_le_sqrt (hcoord j)).trans_eq (Real.sqrt_sq hη.le)
    _ < ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      dsimp [η]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < Fintype.card J + 1)).mpr
      nlinarith
end Green17.PhaseHaar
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
theorem ternaryPhaseProbability_full_support (t : ternaryPhaseSupport) :
    0 < (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} := by
  rw [ternaryPhaseProbability_atom]
  norm_num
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
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Green17.PhaseHaar
def rawRole (j : Fin 3) (x : ternaryPhaseSupport) : Fin 3 := x.val j
theorem measurable_rawRole (j : Fin 3) : Measurable (rawRole j) := measurable_of_finite _
noncomputable def rawSingleMarginal :=
  (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole 0)
instance : IsProbabilityMeasure rawSingleMarginal :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rawRole 0).aemeasurable).mpr inferInstance
def rawWordRole (j : Fin 3) (x : ℕ → ternaryPhaseSupport) (i : ℕ) : Fin 3 := rawRole j (x i)
theorem measurable_rawWordRole (j : Fin 3) : Measurable (rawWordRole j) :=
  measurable_pi_iff.mpr fun i => (measurable_rawRole j).comp (measurable_pi_apply i)
noncomputable def rawJointWordLaw : Measure (ℕ → ternaryPhaseSupport) :=
  Measure.infinitePi (fun _ : ℕ => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
instance : IsProbabilityMeasure rawJointWordLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17
variable {J : Type*} [Countable J] {N : ℕ → ℕ}
noncomputable def phaseWitnessArray
    (P : J → ∀ n, UnitPhaseWord (Fin (N n)) (Fin 3))
    (j : J) (s : Fin 3) (n : ℕ) (i : Fin (N n)) : AddCircle (1 : ℝ) :=
  if s = 0 then 0 else
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm ⟨(P j n).val i s,mem_sphere_zero_iff_norm.mpr ((P j n).property i s)⟩
theorem phaseWitnessArray_anchor
    (P : J → ∀ n, UnitPhaseWord (Fin (N n)) (Fin 3)) (j : J) :
    phaseWitnessArray P j 0 = 0 := by
  funext n i
  simp [phaseWitnessArray]
theorem phaseWitnessArray_eval (P : J → ∀ n, UnitPhaseWord (Fin (N n)) (Fin 3))
    (j : J) (n : ℕ) (h : ∀ i, (P j n).val i 0 = 1) (i : Fin (N n)) (s : Fin 3) :
    (AddCircle.toCircle (phaseWitnessArray P j s n i) : ℂ) = (P j n).val i s := by
  by_cases hs : s = 0
  · subst s
    simp [phaseWitnessArray,h]
  · rw [phaseWitnessArray,if_neg hs]
    let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    let z : Circle := ⟨(P j n).val i s,mem_sphere_zero_iff_norm.mpr ((P j n).property i s)⟩
    have e := congrArg (fun c : Circle => (c : ℂ)) (h.apply_symm_apply z)
    change (h (h.symm z) : ℂ) = (z : ℂ) at e
    simpa only [h,AddCircle.homeomorphCircle_apply] using e
variable (U : Ultrafilter ℕ)
variable (A : J → Fin 3 → ScalarPhaseArray N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
noncomputable def boundedWitnessPhase (j : J) (n : ℕ) (w : Fin (N n) → Fin 3) : ℂ :=
  ∏ i, (AddCircle.toCircle (boundedPhaseFamily U A r j (w i) n i) : ℂ)
theorem boundedWitnessPhase_norm (j : J) (n : ℕ) (w : Fin (N n) → Fin 3) :
    ‖boundedWitnessPhase U A r j n w‖ = 1 := by
  simp [boundedWitnessPhase,norm_prod,Circle.norm_coe]
noncomputable def witnessPhaseCharacter (j : J) (p : phaseDual (⊥ : AddSubgroup (ComplementPhaseGroup U A r))) : ℂ :=
  (AddCircle.toCircle (p.val (complementPhaseIndex U A r j)) : ℂ)
theorem continuous_witnessPhaseCharacter (j : J) : Continuous (witnessPhaseCharacter U A r j) :=
  continuous_subtype_val.comp (continuous_evalPhase (⊥ : AddSubgroup (ComplementPhaseGroup U A r)) _)
theorem wordPhase_role_character (j : J) (n : ℕ) (w : Fin (N n) → (ternaryPhaseSupport)) (a : Fin 3) :
    witnessPhaseCharacter U A r j (phaseRole (complementPhaseInclusion U A r) (ternaryPhaseSupport) a (wordPhase (complementPhaseInclusion U A r) (ternaryPhaseSupport) n w)) =
      ∏ i, (AddCircle.toCircle (complementaryPhaseFamily U A r j ((w i).val a) n i) : ℂ) := by
  change (AddCircle.toCircle ((wordPhase (complementPhaseInclusion U A r) (ternaryPhaseSupport) n w).val (roleEmbed a (complementPhaseIndex U A r j))) : ℂ) = _
  rw [wordPhase_character]
  apply Finset.prod_congr rfl
  intro i _
  have H : atomArray (complementPhaseInclusion U A r) (ternaryPhaseSupport) (roleEmbed a (complementPhaseIndex U A r j)) (w i) =
      (complementPhaseInclusion U A r) (complementPhaseIndex U A r j) ((w i).val a) := by
    unfold atomArray roleEmbed
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,apply_ite (fun g => (complementPhaseInclusion U A r) g _),map_zero,Pi.zero_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [H, complementPhaseIndex_apply]
theorem wordPhase_witness_factorization (j : J) (n : ℕ) (w : Fin (N n) → (ternaryPhaseSupport)) (a : Fin 3) :
    (∏ i, (AddCircle.toCircle (A j ((w i).val a) n i) : ℂ)) =
      witnessPhaseCharacter U A r j (phaseRole (complementPhaseInclusion U A r) (ternaryPhaseSupport) a (wordPhase (complementPhaseInclusion U A r) (ternaryPhaseSupport) n w)) *
        boundedWitnessPhase U A r j n (fun i => (w i).val a) := by
  rw [wordPhase_role_character, boundedWitnessPhase, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Circle.coe_mul,← AddCircle.toCircle_add]
  congr 2
  change A j ((w i).val a) n i =
      A j ((w i).val a) n i - boundedPhaseFamily U A r j ((w i).val a) n i +
        boundedPhaseFamily U A r j ((w i).val a) n i
  exact (sub_add_cancel _ _).symm
theorem boundedWitnessPhase_anchor (hA : ∀ j, A j 0 = 0) (j : J) :
    boundedPhaseFamily U A r j 0 = 0 := by
  simp [boundedPhaseFamily,hA]
theorem complementPhase_hypotheses
    (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
      AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ))) :
    (∀ a ∈ r.ker, a ∈ boundedPhaseSubgroup N (U : Filter ℕ) → a = 0) ∧
    (∀ g s, (complementPhaseInclusion U A r) g s ∈ r.ker) ∧ Function.Injective (complementPhaseInclusion U A r) := by
  exact ⟨fun _ hK hE => phase_relation_eq_zero r hr hE hK,
    complementPhaseInclusion_ker U A r hr,complementPhaseInclusion_injective U A r⟩
end Green17.PhaseHaar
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
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
namespace Green17
noncomputable def matrixEuclideanMap {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] (M : Matrix B A ℝ) :
    EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ B :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap
end Green17
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (D : K → ℕ)
def ternaryMixedRoleLabel (k : K) (j : Fin 3) : ℕ :=
  Encodable.encode (k,j)
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17
def gaussianPairMode (k : Fin 3) (x : ℝ × ℝ) : ℝ :=
  (if k = 1 then x.1 else 1) * (if k = 2 then x.2 else 1)
end Green17
end
section
open MeasureTheory ProbabilityTheory WithLp
namespace Green17.SymmetricChaos
def coordinateRelabel (f : ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n => x (f n)
theorem measurable_coordinateRelabel (f : ℕ → ℕ) : Measurable (coordinateRelabel f) :=
  measurable_pi_iff.mpr (fun n => measurable_pi_apply (f n))
end Green17.SymmetricChaos
end
open Green17.SymmetricChaos
section
open MeasureTheory ProbabilityTheory Filter Matrix
namespace Green17.PhaseHaar
variable {J K : Type} [Encodable J] [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (s : J → ∀ i, S i) (D : K → ℕ)
abbrev PhysicalResidualLabel (J K : Type) := (J × Fin 2) ⊕ (K ⊕ K)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory Matrix
namespace Green17.PhaseHaar
abbrev ComplementResidualIndex := (ℕ × ℕ) ⊕ Unit
variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Matrix
open scoped InnerProductSpace Topology
namespace Green17.PhaseHaar
abbrev GlobalResidualLabel := PhysicalResidualLabel ℕ ComplementResidualIndex
variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
namespace Green17.PhaseHaar
variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
def residualKeyAt (n : ℕ) : ComplementResidualIndex :=
  (Encodable.decode (α := ComplementResidualIndex) n).getD (.inr ())
def residualRoleRead (j : Fin 3) : (ℕ → ℝ) → ℕ → ℝ :=
  coordinateRelabel (fun n => ternaryMixedRoleLabel (Sum.inr (Sum.inr (residualKeyAt n)) : GlobalResidualLabel) j)
end Green17.PhaseHaar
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
noncomputable def roleHybridSiteMode (b : Bool) (k : Fin 3) :
    RoleHybridSite b → ℝ :=
  match b with
  | true => gaussianPairMode k
  | false => ternaryNoiseScore k
end Green17
end
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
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
end Green17.PhaseHaar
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
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
variable {R : Type*} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]
abbrev RoleRawSpace (R : Type*) (b : Bool) := R × (ℕ → RoleHybridSite b)
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
abbrev JointRawResidualSpace := (ℕ → ℝ) × (ℕ → ternaryPhaseSupport)
abbrev ResidualWord (b : Bool) := RoleRawSpace (ℕ → ℝ) b
def fullTernaryTerminalRead (j : Fin 3) (x : JointRawResidualSpace) : ResidualWord false :=
  (residualRoleRead j x.1,rawWordRole j x.2)
variable (ξ γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]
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
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
set_option maxHeartbeats 1800000 in
include termHyp in
theorem exists_originalTernary_terminalLaw
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (ξ : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ResidualWord false → ℝ),
      ξ ∈ catalogueLaws.exists.choose ∧
      (∀ r, Measurable (Z r)) ∧
      ∀ (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ),
        Tendsto (fun i => hybridCharacteristic (fun _ : Fin (N i) => false)
          (fun j : s => c j.val.1 i) (fun j => j.val.2) β t) (U : Filter ℕ)
        (𝓝 (∫ x : JointRawResidualSpace, smoothPhase t
          (∑ j : s, β j * Z j.val.1 (fullTernaryTerminalRead j.val.2 x))
            ∂((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw))) := by
  exact ((terminalFilters catalogueLaws.exists.choose).exists.choose_spec U).mp
    (termHyp.out U) N hN hU hGrow c d hd R hR0 hR
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17
noncomputable def complexWitnessRealPart {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) (x : Fin n → Fin 3) : ℝ :=
  if b then (f x).im else (f x).re
theorem complexWitnessRealPart_coeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) (k : Fin n → Fin 3) :
    ternaryWordCoeff (complexWitnessRealPart f b) k =
      complexWitnessRealPart (complexTernaryCoeff f) b k := by
  cases b
  · simp only [complexWitnessRealPart,Bool.false_eq_true,ite_false]
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.re_sum,Complex.re_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [complexWitnessRealPart,Complex.mul_re,mul_assoc]
  · simp only [complexWitnessRealPart,ite_true]
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.im_sum,Complex.im_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [complexWitnessRealPart,Complex.mul_im,mul_assoc]
theorem complexWitnessRealPart_degree {n : ℕ} (d : ℕ)
    (f : (Fin n → Fin 3) → ℂ) (b : Bool)
    (h : ∀ k, d < ternaryWordDegree k → complexTernaryCoeff f k = 0)
    (k : Fin n → Fin 3) (hk : d < siteModeDegree k) :
    ternaryWordCoeff (complexWitnessRealPart f b) k = 0 := by
  have hz : complexTernaryCoeff f k = 0 := h k (by
    simpa only [siteModeDegree,ternaryWordDegree,Fintype.card_subtype] using hk)
  rw [complexWitnessRealPart_coeff]
  cases b <;> simp [complexWitnessRealPart,hz]
theorem complexWitnessRealPart_energy {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) :
    (∑ k, (ternaryWordCoeff (complexWitnessRealPart f b) k)^2) ≤
      CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight) f := by
  rw [← ternaryWordCoeff_parseval,CharacteristicQuantization.energy]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ ((CharacteristicRefinement.ternaryWordMass_mem n).1 x)
  rw [← sq_abs (complexWitnessRealPart f b x)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  cases b
  · simpa [complexWitnessRealPart] using Complex.abs_re_le_norm (f x)
  · simpa [complexWitnessRealPart] using Complex.abs_im_le_norm (f x)
theorem ternaryDegreeProject_high_zero {n : ℕ} (d : ℕ)
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) (h : d < ternaryWordDegree k) :
    complexTernaryCoeff (ternaryDegreeProject d f) k = 0 := by
  unfold complexTernaryCoeff
  rw [ternaryProject_inner_mode,if_neg (not_le.mpr h)]
theorem ternaryDegreeProject_eq_of_high_zero {n : ℕ} (d : ℕ)
    (f : (Fin n → Fin 3) → ℂ)
    (h : ∀ k, d < ternaryWordDegree k → complexTernaryCoeff f k = 0) :
    ternaryDegreeProject d f = f := by
  funext x
  apply Complex.ext
  · have he : (f x).re = _ := ternaryWordScore_expansion (complexWitnessRealPart f false) x
    rw [he]
    simp only [ternaryDegreeProject,Complex.re_sum,complexTernaryMode,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [complexWitnessRealPart_coeff]
    by_cases hk : ternaryWordDegree k ≤ d
    · simp [complexWitnessRealPart,hk]
    · simp [complexWitnessRealPart,hk,h k (lt_of_not_ge hk)]
  · have he : (f x).im = _ := ternaryWordScore_expansion (complexWitnessRealPart f true) x
    rw [he]
    simp only [ternaryDegreeProject,Complex.im_sum,complexTernaryMode,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [complexWitnessRealPart_coeff]
    by_cases hk : ternaryWordDegree k ≤ d
    · simp [complexWitnessRealPart,hk]
    · simp [complexWitnessRealPart,hk,h k (lt_of_not_ge hk)]
theorem jointHybridPolynomial_allTernary_witness {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) (j : Fin 3)
    (x : Fin n → ternaryPhaseSupport) :
    jointHybridPolynomial (fun _ : Fin n => false) j (ternaryWordCoeff (complexWitnessRealPart f b)) x =
      complexWitnessRealPart f b (fun i => (x i).val j) := by
  exact (ternaryWordScore_expansion (complexWitnessRealPart f b) _).symm
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
variable {J : Type*} [Encodable J] {N : ℕ → ℕ}
noncomputable def encodedComplexWitnessCoefficients
    (V : J → ∀ i, TWord (N i) → ℂ) (a i : ℕ) (k : TWord (N i)) : ℝ :=
  ((Encodable.decode (α := J × Bool) a).elim 0
    (fun j => ternaryWordCoeff (complexWitnessRealPart (V j.1 i) j.2) k))
def encodedComplexWitnessDegrees (d : J → ℕ) (a : ℕ) : ℕ :=
  (Encodable.decode (α := J × Bool) a).elim 0 (fun j => d j.1)
theorem encodedComplexWitnessCoefficients_high_zero
    (V : J → ∀ i, TWord (N i) → ℂ) (d : J → ℕ)
    (hD : ∀ j i k, d j < ternaryWordDegree k → complexTernaryCoeff (V j i) k = 0)
    (a i : ℕ) (k : TWord (N i))
    (hk : encodedComplexWitnessDegrees d a < siteModeDegree k) :
    encodedComplexWitnessCoefficients V a i k = 0 := by
  unfold encodedComplexWitnessCoefficients encodedComplexWitnessDegrees at *
  cases h : Encodable.decode (α := J × Bool) a with
  | none => rfl
  | some j =>
    rw [h] at hk
    exact complexWitnessRealPart_degree _ _ _ (hD j.1 i) _ hk
theorem encodedComplexWitnessCoefficients_energy
    (V : J → ∀ i, TWord (N i) → ℂ)
    (hE : ∀ j i, CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight) (V j i) ≤ 1)
    (a i : ℕ) :
    (∑ k, (encodedComplexWitnessCoefficients V a i k)^2) ≤ (1 : ℝ)^2 := by
  unfold encodedComplexWitnessCoefficients
  cases h : Encodable.decode (α := J × Bool) a with
  | none => simp
  | some j =>
    simpa using (complexWitnessRealPart_energy (V j.1 i) j.2).trans (hE j.1 i)
theorem encodedComplexWitnessCoefficients_read
    (V : J → ∀ i, TWord (N i) → ℂ) (q : J) (b : Bool) (i : ℕ) (j : Fin 3)
    (x : Fin (N i) → ternaryPhaseSupport) :
    jointHybridPolynomial (fun _ : Fin (N i) => false) j
      (encodedComplexWitnessCoefficients V (Encodable.encode (q,b)) i) x =
        complexWitnessRealPart (V q i) b (fun t => (x t).val j) := by
  have H : encodedComplexWitnessCoefficients V (Encodable.encode (q,b)) i =
      ternaryWordCoeff (complexWitnessRealPart (V q i) b) := by
    funext k
    simp [encodedComplexWitnessCoefficients,Encodable.encodek]
  rw [H]
  exact jointHybridPolynomial_allTernary_witness (V q i) b j x
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace Green17.CharacteristicRefinement
theorem tight_compact_prod_countable {I K B E : Type*} [Encodable K]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (μ : I → Measure (B × (K → E)))
    (h : ∀ j : K, IsTightMeasureSet (Set.range fun i => (μ i).map fun x => x.2 j)) :
    IsTightMeasureSet (Set.range μ) := by
  classical
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  let w (j : ℕ) : ℝ≥0∞ := 2 ^ (-1 - (j : ℤ))
  have hw (j : ℕ) : 0 < ε * w j := by
    apply ENNReal.mul_pos hε.ne'
    change (2 : ℝ≥0∞) ^ (-1 - (j : ℤ)) ≠ 0
    rw [show -1 - (j : ℤ) = -((j + 1 : ℕ) : ℤ) by omega, ENNReal.zpow_neg, zpow_natCast]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.top_ne_ofNat.symm)
  choose C hC hc using fun j =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h j) (ε * w (Encodable.encode j)) (hw _)
  refine ⟨(Set.univ : Set B) ×ˢ Set.pi Set.univ C,
    isCompact_univ.prod (by convert isCompact_pi_infinite hC using 1; ext x; simp [Set.mem_pi]), ?_⟩
  rintro _ ⟨i,rfl⟩
  have he : ((Set.univ : Set B) ×ˢ (Set.pi Set.univ C))ᶜ =
      ⋃ j : K, (fun x : B × (K → E) => x.2 j) ⁻¹' (C j)ᶜ := by
    ext x
    simp [Set.mem_pi]
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' j, ε * w (Encodable.encode j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hm : Measurable (fun x : B × (K → E) => x.2 j) := (measurable_pi_apply j).comp measurable_snd
      rw [← Measure.map_apply hm
        (hC j).isClosed.measurableSet.compl]
      exact hc j _ ⟨i,rfl⟩
    _ ≤ ∑' n, ε * w n := ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective (fun n => ε * w n)
    _ = ε := by rw [ENNReal.tsum_mul_left]; simp [w, ENNReal.tsum_two_zpow_neg_add_one]
theorem exists_tight_probability_ultralimit {I Ω : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [T2Space Ω]
    (U : Ultrafilter I) (μ : I → ProbabilityMeasure Ω)
    (h : IsTightMeasureSet (Set.range fun i => (μ i : Measure Ω))) :
    ∃ ν : ProbabilityMeasure Ω, Tendsto μ (U : Filter I) (𝓝 ν) := by
  have he : {((m : ProbabilityMeasure Ω) : Measure Ω) | m ∈ Set.range μ} =
      Set.range (fun i => (μ i : Measure Ω)) := by
    ext m
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨μ i,⟨i,rfl⟩,rfl⟩
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [he]; exact h)
  obtain ⟨ν,_,hν⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  exact ⟨ν,hν⟩
theorem isTight_empirical_complex_of_energy {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (v : ∀ i, X i → ℂ)
    (hv : ∀ i, CharacteristicQuantization.energy (w i) (v i) ≤ 1) :
    IsTightMeasureSet (Set.range (fun i => (empiricalProbability (w i) (hw i) (hw1 i) (v i) : Measure ℂ))) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅,isCompact_empty,fun μ _ => htop ▸ le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
  let R := Real.sqrt (1/ε.toReal)
  have hR : 0 < R := Real.sqrt_pos_of_pos (by positivity)
  have hR2 : R^2 = 1/ε.toReal := Real.sq_sqrt (by positivity)
  let C := Metric.closedBall (0 : ℂ) R
  have hC : IsCompact C := isCompact_closedBall _ _
  refine ⟨C,hC,?_⟩
  rintro μ ⟨i,rfl⟩
  rw [empiricalProbability_apply _ _ _ _ hC.isClosed.measurableSet.compl,← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ x, (w i x * ‖v i x‖^2)/(R^2) := by
      apply Finset.sum_le_sum
      intro x _
      have hmem : v i x ∈ C ↔ ‖v i x‖ ≤ R := by simp [C,Metric.mem_closedBall,dist_zero_right]
      by_cases hx : R < ‖v i x‖
      · have hx' : v i x ∈ Cᶜ := by rw [Set.mem_compl_iff,hmem]; exact not_le.mpr hx
        rw [if_pos hx',le_div_iff₀ (sq_pos_of_pos hR)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx.le 2) (hw i x)
      · have hx' : v i x ∉ Cᶜ := by rw [Set.mem_compl_iff,not_not,hmem]; exact le_of_not_gt hx
        rw [if_neg hx']
        exact div_nonneg (mul_nonneg (hw i x) (sq_nonneg _)) (sq_nonneg _)
    _ = CharacteristicQuantization.energy (w i) (v i)/(R^2) := by
      rw [CharacteristicQuantization.energy,Finset.sum_div]
    _ ≤ 1/(R^2) := div_le_div_of_nonneg_right (hv i) (sq_nonneg _)
    _ = ε.toReal := by rw [hR2,one_div,one_div,inv_inv]
end Green17.CharacteristicRefinement
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
noncomputable def cappedComplexObservation {K I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ) (j : K) (i : I) (x : Y i) : ℂ :=
  if CharacteristicQuantization.energy (w i) (V j i) ≤ 1 then V j i x else 0
theorem cappedComplexObservation_energy {K I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ) (j : K) (i : I) :
    CharacteristicQuantization.energy (w i) (cappedComplexObservation w V j i) ≤ 1 := by
  classical
  by_cases h : CharacteristicQuantization.energy (w i) (V j i) ≤ 1
  · have he : cappedComplexObservation w V j i = V j i := by funext x; simp [cappedComplexObservation,h]
    rwa [he]
  · have he : cappedComplexObservation w V j i = fun _ => 0 := by funext x; simp [cappedComplexObservation,h]
    rw [he]
    simp [CharacteristicQuantization.energy]
theorem cappedComplexObservation_eventually_eq {K I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    {l : Filter I} (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ) (j : K)
    (h : ∀ᶠ i in l, CharacteristicQuantization.energy (w i) (V j i) ≤ 1) :
    ∀ᶠ i in l, cappedComplexObservation w V j i = V j i := by
  filter_upwards [h] with i hi
  funext x
  simp [cappedComplexObservation,hi]
theorem exists_countable_capped_complex_observation_law {I K B : Type*} [Encodable K]
    {Y : I → Type*} [∀ i, Fintype (Y i)]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    (U : Ultrafilter I)
    (w : ∀ i, Y i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (phaseMark : ∀ i, Y i → B) (V : K → ∀ i, Y i → ℂ) :
    ∃ ν : ProbabilityMeasure (B × (K → ℂ)),
      Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
        (fun x => (phaseMark i x,fun j => cappedComplexObservation w V j i x)))
        (U : Filter I) (𝓝 ν) := by
  let F (i : I) (x : Y i) : B × (K → ℂ) :=
    (phaseMark i x,fun j => cappedComplexObservation w V j i x)
  let P (i : I) := empiricalProbability (w i) (hw i) (hw1 i) (F i)
  apply exists_tight_probability_ultralimit U P
  apply tight_compact_prod_countable
  intro j
  let π : B × (K → ℂ) → ℂ := fun x => x.2 j
  have hp : Measurable π := (measurable_pi_apply j).comp measurable_snd
  have h (i : I) : ((P i : Measure (B × (K → ℂ))).map π) =
      (empiricalProbability (w i) (hw i) (hw1 i) (cappedComplexObservation w V j i) : Measure ℂ) :=
    congrArg ProbabilityMeasure.toMeasure (empiricalProbability_map _ _ _ (F i) π hp)
  change IsTightMeasureSet (Set.range fun i => ((P i : Measure (B × (K → ℂ))).map π))
  rw [show (fun i => ((P i : Measure (B × (K → ℂ))).map π)) =
    (fun i => (empiricalProbability (w i) (hw i) (hw1 i) (cappedComplexObservation w V j i) : Measure ℂ)) from funext h]
  exact isTight_empirical_complex_of_energy w hw hw1 _ (cappedComplexObservation_energy w V j)
end Green17.CharacteristicRefinement
end
section
open MeasureTheory Set
open scoped Topology
namespace Green17.CharacteristicRefinement
def finiteObservation {K E : Type*} (s : Finset K) :
    (K → E) → (s → E) := fun x j => x j.val
theorem measurable_finiteObservation {K E : Type*} [MeasurableSpace E] (s : Finset K) :
    Measurable (finiteObservation (E := E) s) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
theorem continuous_finiteObservation {K E : Type*} [TopologicalSpace E] (s : Finset K) :
    Continuous (finiteObservation (E := E) s) :=
  continuous_pi fun j => continuous_apply j.val
theorem countableObservation_measure_ext {K E : Type*} [MeasurableSpace E]
    (μ ν : Measure (K → E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Finset K, μ.map (finiteObservation s) = ν.map (finiteObservation s)) : μ = ν := by
  classical
  have hUniv : μ Set.univ = ν Set.univ := by
    have H := congrArg (fun (p : Measure ((∅ : Finset K) → E)) => p Set.univ) (h ∅)
    simpa only [Measure.map_apply (measurable_finiteObservation _) MeasurableSet.univ,
      Set.preimage_univ] using H
  refine ext_of_generate_finite (measurableCylinders (fun _ : K => E))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ hUniv
  intro A hA
  obtain ⟨s,C,hC,rfl⟩ := (mem_measurableCylinders A).mp hA
  change μ ((finiteObservation s) ⁻¹' C) = ν ((finiteObservation s) ⁻¹' C)
  rw [← Measure.map_apply (measurable_finiteObservation _) hC,h s,
    Measure.map_apply (measurable_finiteObservation _) hC]
theorem baseCountableObservation_measure_ext {K B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (μ ν : Measure (B × (K → E))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Finset K, μ.map (Prod.map id (finiteObservation s)) =
      ν.map (Prod.map id (finiteObservation s))) : μ = ν := by
  apply Measure.ext_prod
  intro S T hS hT
  let p (ρ : Measure (B × (K → E))) := (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd
  have hp (ρ : Measure (B × (K → E))) [IsFiniteMeasure ρ] : IsFiniteMeasure (p ρ) := by
    unfold p
    infer_instance
  have hEq : p μ = p ν := by
    apply countableObservation_measure_ext
    intro s
    apply Measure.ext
    intro A hA
    let Q := Prod.map (id : B → B) (finiteObservation (E := E) s)
    have hQ : Measurable Q := measurable_id.prodMap (measurable_finiteObservation s)
    have H (ρ : Measure (B × (K → E))) :
        ((p ρ).map (finiteObservation s)) A = (ρ.map Q) (S ×ˢ A) := by
      rw [Measure.map_apply (measurable_finiteObservation s) hA,
        Measure.map_apply measurable_snd ((measurable_finiteObservation s) hA),
        Measure.restrict_apply (measurable_snd ((measurable_finiteObservation s) hA)),
        Measure.map_apply hQ (hS.prod hA)]
      congr 1
      ext x
      exact and_comm
    rw [H μ,H ν,h s]
  have H (ρ : Measure (B × (K → E))) : p ρ T = ρ (S ×ˢ T) := by
    rw [Measure.map_apply measurable_snd hT,Measure.restrict_apply (measurable_snd hT)]
    congr 1
    ext x
    exact and_comm
  rw [← H μ,← H ν,hEq]
end Green17.CharacteristicRefinement
end
section
open Filter MeasureTheory Set
open scoped Topology
namespace Green17.PhaseHaar
open Green17.CharacteristicRefinement
variable {G S K : Type*} [AddCommGroup G] [Countable G] [Countable K] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]
noncomputable def countablePhaseFeatures
    (y : (n : ℕ) → (Fin (N n) → D) → (K → ℂ)) (n : ℕ) :
    ProbabilityMeasure (phaseDual (phaseResonance F D) × (K → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => μ).map (fun x => (wordPhase F D n x,y n x)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩
theorem countablePhaseFeatures_map_finite
    (y : (n : ℕ) → (Fin (N n) → D) → (K → ℂ)) (s : Finset K) (n : ℕ) :
    (countablePhaseFeatures F D μ y n).map (f := Prod.map id (finiteObservation s)) (measurable_id.prodMap (measurable_finiteObservation s)).aemeasurable =
      empiricalPhaseFeatures F D μ (fun n x => finiteObservation s (y n x)) n := by
  classical
  apply Subtype.ext
  change (((Measure.pi fun _ : Fin (N n) => μ).map
    (fun x => (wordPhase F D n x,y n x))).map (Prod.map id (finiteObservation s))) = _
  rw [Measure.map_map (measurable_id.prodMap (measurable_finiteObservation s)) (measurable_of_finite _)]
  rfl
set_option maxHeartbeats 600000 in
theorem countablePhaseFeatures_limit_independent
    (U : Ultrafilter ℕ) (L : AddSubgroup (ScalarPhaseArray N))
    (hL : ∀ a ∈ L, a ∈ boundedPhaseSubgroup N (U : Filter ℕ) → a = 0)
    (hF : ∀ g s, F g s ∈ L)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (y : (n : ℕ) → (Fin (N n) → D) → (K → ℂ))
    (ξ : ProbabilityMeasure (phaseDual (phaseResonance F D) × (K → ℂ)))
    (hlim : Tendsto (countablePhaseFeatures F D μ y) (U : Filter ℕ) (𝓝 ξ))
    (M : Finset K → Type*)
    (happrox : ∀ (s : Finset K) (ε : ℝ), 0 < ε → ∃ A : FeatureModes U N μ s (M s),
      ∀ᶠ n in (U : Filter ℕ),
        (∫ x : Fin (N n) → D, dist (finiteObservation s (y n x)) (A.eval n x)
          ∂(Measure.pi fun _ => μ)) < ε) :
    ξ.val = (phaseHaar (phaseResonance F D)).prod (ξ.val.map Prod.snd) := by
  classical
  let R := phaseResonance F D
  letI : IsProbabilityMeasure ξ.val := ξ.property
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  apply baseCountableObservation_measure_ext
  intro s
  let q := finiteObservation (E := ℂ) s
  let Q := Prod.map (id : phaseDual R → phaseDual R) q
  have hq : Measurable q := measurable_finiteObservation s
  have hQ : Measurable Q := measurable_id.prodMap hq
  have hξ : Tendsto (empiricalPhaseFeatures F D μ (fun n x => q (y n x)))
      (U : Filter ℕ) (𝓝 (ξ.map hQ.aemeasurable)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ξ hlim
      (continuous_id.prodMap (continuous_finiteObservation s))).congr' ?_
    exact .of_forall fun n => countablePhaseFeatures_map_finite F D μ y s n
  have h := empiricalPhaseFeatures_tight_independent F D μ U L hL hF o ho hμ
    (fun n x => q (y n x)) (ξ.map hQ.aemeasurable) hξ (happrox s)
  change (ξ.map hQ.aemeasurable).val = ((phaseHaar R).prod (ξ.val.map Prod.snd)).map Q
  have hc : (ξ.map hQ.aemeasurable).val.map Prod.snd = (ξ.val.map Prod.snd).map q := by
    change (ξ.val.map Q).map Prod.snd = _
    rw [Measure.map_map measurable_snd hQ,Measure.map_map hq measurable_snd]
    rfl
  rw [hc] at h
  rw [h]
  rw [← Measure.map_prod_map _ _ measurable_id hq]
  simp [R]
end Green17.PhaseHaar
end
section
open scoped BigOperators
namespace Green17
open Classical
theorem ternaryBaseMass_cycle (a b c : Fin 3) :
    ternaryBaseMass a b c = ternaryBaseMass b c a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num +decide [ternaryBaseMass,ternaryAtomSupport]
theorem ternaryTensor_cycle {n : ℕ} (f g h : (Fin n → Fin 3) → ℂ) :
    tensorCorr ternaryBaseMass f g h = tensorCorr ternaryBaseMass g h f := by
  rw [tensorCorr_swap_left, tensorCorr_swap_endpoints]
  congr 1
  funext a b c
  exact ternaryBaseMass_cycle c a b
theorem tensorCorr_telescope {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (w : A → A → A → ℝ) (f g : (I → A) → ℂ) :
    tensorCorr w f f f - tensorCorr w g g g =
      tensorCorr w (fun x => f x-g x) f f +
      tensorCorr w g (fun x => f x-g x) f +
      tensorCorr w g g (fun x => f x-g x) := by
  unfold tensorCorr
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring
theorem ternary_replace_three_roles {n : ℕ} (f g : (Fin n → Fin 3) → ℂ)
    (ε : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (h : ∀ B C : (Fin n → Fin 3) → ℂ, (∀ x, ‖B x‖ ≤ 1) → (∀ x, ‖C x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass B (fun x => f x-g x) C‖ ≤ ε) :
    ‖tensorCorr ternaryBaseMass f f f - tensorCorr ternaryBaseMass g g g‖ ≤ 3*ε := by
  rw [tensorCorr_telescope]
  let R := fun x => f x-g x
  have H₁ : ‖tensorCorr ternaryBaseMass R f f‖ ≤ ε := by
    rw [← ternaryTensor_cycle f R f]
    exact h f f hf hf
  have H₂ : ‖tensorCorr ternaryBaseMass g R f‖ ≤ ε := h g f hg hf
  have H₃ : ‖tensorCorr ternaryBaseMass g g R‖ ≤ ε := by
    rw [ternaryTensor_cycle g g R]
    exact h g g hg hg
  have H₄ := norm_add_le (tensorCorr ternaryBaseMass R f f) (tensorCorr ternaryBaseMass g R f)
  exact (norm_add_le _ _).trans (by linarith [H₄,H₃,H₂,H₁])
end Green17
end
section
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy
noncomputable def levelApproximation {ι : Type} {n : ι → ℕ}
    (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n)
    (i : ι) (x : TWord (n i)) : ℂ :=
  (cellMean (tensorWordMass ternaryNoiseWeight)
    (fun y => if mark i y then 1 else 0) (A.label i) (A.label i x) : ℝ)
noncomputable def selfTernaryCorr {n : ℕ} (f : TWord n → ℂ) : ℂ :=
  tensorCorr ternaryBaseMass f f f
include invHyp in
theorem characteristicCascade_counting_close {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (k : ℕ) :
    ∀ᶠ i in (U : Filter ι), ‖selfTernaryCorr (fun x : TWord (n i) => if mark i x then 1 else 0) -
      selfTernaryCorr (levelApproximation mark (characteristicCascade U n mark ε hε base (k+1)) i)‖ ≤
      3*ε k := by
  filter_upwards [characteristicCascade_good U n mark ε hε base k] with i hi
  let A := characteristicCascade U n mark ε hε base (k+1)
  let f (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  let w := tensorWordMass (n := n i) ternaryNoiseWeight
  have hw := (ternaryWordMass_mem (n i)).1
  have hf0 (x : TWord (n i)) : 0 ≤ f x := by unfold f; split <;> norm_num
  have hf1 (x : TWord (n i)) : f x ≤ 1 := by unfold f; split <;> norm_num
  have hg (x : TWord (n i)) : ‖levelApproximation mark A i x‖ ≤ 1 := by
    change ‖(cellMean w f (A.label i) (A.label i x) : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cellMean_nonneg w f _ _ hw hf0)]
    exact cellMean_le_one w f _ _ hw hf1
  change ‖tensorCorr ternaryBaseMass (fun x => if mark i x then 1 else 0)
      (fun x => if mark i x then 1 else 0) (fun x => if mark i x then 1 else 0) -
    tensorCorr ternaryBaseMass (levelApproximation mark A i) (levelApproximation mark A i)
      (levelApproximation mark A i)‖ ≤ _
  apply ternary_replace_three_roles _ _ _ (fun x => by split <;> simp) hg
  intro B C hB hC
  have ht := (hi B C hB hC).le
  convert ht using 3 <;> try rfl
  funext x
  unfold residual levelApproximation
  rw [Complex.ofReal_sub]
  by_cases h : mark i x = true <;> simp [h,A]
include invHyp in
theorem characteristicCascade_counting_limit {ι : Type} (U : Ultrafilter ι) (n : ι → ℕ)
    (mark : ∀ i, TWord (n i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (base : CharacteristicLevel n) (c : ℂ) (m : ℕ → ℂ)
    (hzero : Tendsto ε atTop (𝓝 0))
    (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (n i) =>
      if mark i x then 1 else 0)) (U : Filter ι) (𝓝 c))
    (hm : ∀ k, Tendsto (fun i => selfTernaryCorr
      (levelApproximation mark (characteristicCascade U n mark ε hε base (k+1)) i))
      (U : Filter ι) (𝓝 (m k))) :
    Tendsto m atTop (𝓝 c) := by
  have hclose (k : ℕ) : ‖c-m k‖ ≤ 3*ε k :=
    le_of_tendsto_of_tendsto ((hc.sub (hm k)).norm) tendsto_const_nhds
      (characteristicCascade_counting_close U n mark ε hε base k)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hT : Tendsto (fun k => 3*ε k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul hzero
  apply squeeze_zero' (.of_forall fun k => dist_nonneg (x := m k) (y := c)) _ hT
  exact .of_forall fun k => by rw [dist_comm,dist_eq_norm]; exact hclose k
end Green17.CharacteristicRefinement
end
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Filter
theorem cell_ratio_mem {p m : ℝ} (hm0 : 0 ≤ m) (hmp : m ≤ p) :
    0 ≤ m/p ∧ m/p ≤ 1 := by
  have hp : 0 ≤ p := hm0.trans hmp
  constructor
  · exact div_nonneg hm0 hp
  rcases hp.eq_or_lt with hz | hp
  · simp [← hz]
  · exact (div_le_one hp).mpr hmp
theorem tendsto_triple_cell {ι : Type*} {l : Filter ι} [l.NeBot]
    {q : ι → ℝ} {q₀ : ℝ} {p m : Fin 3 → ι → ℝ} {p₀ m₀ : Fin 3 → ℝ}
    (hq : Tendsto q l (𝓝 q₀))
    (hp : ∀ j, Tendsto (p j) l (𝓝 (p₀ j)))
    (hm : ∀ j, Tendsto (m j) l (𝓝 (m₀ j)))
    (hb : ∀ᶠ i in l, 0 ≤ q i ∧ ∀ j, q i ≤ p j i ∧ 0 ≤ m j i ∧ m j i ≤ p j i) :
    Tendsto (fun i => q i * ∏ j : Fin 3, m j i / p j i) l
      (𝓝 (q₀ * ∏ j : Fin 3, m₀ j / p₀ j)) := by
  by_cases hq0 : q₀ = 0
  · subst q₀
    simp only [zero_mul]
    apply squeeze_zero' _ _ hq
    · filter_upwards [hb] with i hi
      exact mul_nonneg hi.1 (Finset.prod_nonneg fun j _ => (cell_ratio_mem (hi.2 j).2.1 (hi.2 j).2.2).1)
    · filter_upwards [hb] with i hi
      apply mul_le_of_le_one_right hi.1
      calc
        _ ≤ ∏ _ : Fin 3, (1 : ℝ) := Finset.prod_le_prod
          (fun j _ => (cell_ratio_mem (hi.2 j).2.1 (hi.2 j).2.2).1)
          (fun j _ => (cell_ratio_mem (hi.2 j).2.1 (hi.2 j).2.2).2)
        _ = _ := by simp
  · have hqnonneg : 0 ≤ q₀ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hq (hb.mono fun _ hi => hi.1)
    have hqpos : 0 < q₀ := lt_of_le_of_ne hqnonneg (Ne.symm hq0)
    have hpos (j : Fin 3) : 0 < p₀ j := hqpos.trans_le
      (le_of_tendsto_of_tendsto hq (hp j) (hb.mono fun _ hi => (hi.2 j).1))
    exact hq.mul (tendsto_finsetProd _ fun j _ => (hm j).div (hp j) (hpos j).ne')
theorem tendsto_triple_table {ι Y : Type*} [Fintype Y] {l : Filter ι} [l.NeBot]
    {q : ι → (Fin 3 → Y) → ℝ} {q₀ : (Fin 3 → Y) → ℝ}
    {p m : ι → Y → ℝ} {p₀ m₀ : Y → ℝ}
    (hq : ∀ a, Tendsto (fun i => q i a) l (𝓝 (q₀ a)))
    (hp : ∀ y, Tendsto (fun i => p i y) l (𝓝 (p₀ y)))
    (hm : ∀ y, Tendsto (fun i => m i y) l (𝓝 (m₀ y)))
    (hb : ∀ a, ∀ᶠ i in l, 0 ≤ q i a ∧
      ∀ j : Fin 3, q i a ≤ p i (a j) ∧ 0 ≤ m i (a j) ∧ m i (a j) ≤ p i (a j)) :
    Tendsto (fun i => ∑ a : Fin 3 → Y, q i a * ∏ j : Fin 3, m i (a j) / p i (a j)) l
      (𝓝 (∑ a : Fin 3 → Y, q₀ a * ∏ j : Fin 3, m₀ (a j) / p₀ (a j))) :=
  tendsto_finsetSum _ fun a _ => tendsto_triple_cell (hq a) (fun j => hp (a j))
    (fun j => hm (a j)) (hb a)
end Green17.CharacteristicRefinement
end
section
open scoped BigOperators Topology
namespace Green17.CharacteristicRefinement
open Green17 Filter FiniteFactorEnergy
open Classical
def roleWord {Y : Type*} (l x y : Y) : Fin 3 → Y := ![l,x,y]
noncomputable def jointTernaryCells {n : ℕ} {Y : Type*}
    (a : TWord n → Y) (b : Fin 3 → Y) : ℝ :=
  ∑ x : TWord n, ∑ y : TWord n, ∑ l : TWord n,
    if roleWord (a l) (a x) (a y) = b then productAtomMass (fun _ => ternaryBaseMass) l x y else 0
theorem jointTernaryCells_nonneg {n : ℕ} {Y : Type*} (a : TWord n → Y) (b : Fin 3 → Y) :
    0 ≤ jointTernaryCells a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split
    · exact Finset.prod_nonneg fun _ _ => ternaryBaseMass_nonneg _ _ _
    · exact le_rfl
private theorem sum3_rotate {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid R] (F : A → B → C → R) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm
private theorem sum4_move_first {A B C D R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [AddCommMonoid R] (F : A → B → C → D → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, F a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => (sum3_rotate (fun c d a => F a b c d)).symm
private theorem oneSite_first (a : Fin 3) :
    (∑ x, ∑ y, ternaryBaseMass a x y) = ternaryNoiseWeight a := by
  fin_cases a <;> norm_num +decide [Fin.sum_univ_three,ternaryBaseMass,ternaryAtomSupport,ternaryNoiseWeight]
private theorem oneSite_last (a : Fin 3) :
    (∑ l, ∑ x, ternaryBaseMass l x a) = ternaryNoiseWeight a := by
  fin_cases a <;> norm_num +decide [Fin.sum_univ_three,ternaryBaseMass,ternaryAtomSupport,ternaryNoiseWeight]
theorem ternaryWord_first_marginal {n : ℕ} (l : TWord n) :
    (∑ x : TWord n, ∑ y : TWord n, productAtomMass (fun _ => ternaryBaseMass) l x y) =
      tensorWordMass ternaryNoiseWeight l := by
  unfold productAtomMass tensorWordMass
  rw [sum_two_words_prod (fun i x y => ternaryBaseMass (l i) x y)]
  exact Finset.prod_congr rfl fun i _ => oneSite_first (l i)
theorem ternaryWord_middle_marginal {n : ℕ} (x : TWord n) :
    (∑ y : TWord n, ∑ l : TWord n, productAtomMass (fun _ => ternaryBaseMass) l x y) =
      tensorWordMass ternaryNoiseWeight x := by
  rw [Finset.sum_comm]
  change leftMass (productAtomMass (fun _ => ternaryBaseMass)) x = _
  rw [productAtomMass_left]
  simp only [tensorWordMass,ternaryBaseMass_left_uniform,ternaryNoiseWeight]
theorem ternaryWord_last_marginal {n : ℕ} (y : TWord n) :
    (∑ x : TWord n, ∑ l : TWord n, productAtomMass (fun _ => ternaryBaseMass) l x y) =
      tensorWordMass ternaryNoiseWeight y := by
  rw [Finset.sum_comm]
  unfold productAtomMass tensorWordMass
  rw [sum_two_words_prod (fun i l x => ternaryBaseMass l x (y i))]
  exact Finset.prod_congr rfl fun i _ => oneSite_last (y i)
theorem jointTernaryCells_le_marginal {n : ℕ} {Y : Type*} (a : TWord n → Y) (b : Fin 3 → Y)
    (j : Fin 3) :
    jointTernaryCells a b ≤ cellMass (tensorWordMass ternaryNoiseWeight) a (b j) := by
  let w (l x y : TWord n) := productAtomMass (fun _ => ternaryBaseMass) l x y
  have hle : jointTernaryCells a b ≤ ∑ x, ∑ y, ∑ l,
      if roleWord (a l) (a x) (a y) j = b j then w l x y else 0 := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro l _
    have hw : 0 ≤ w l x y := Finset.prod_nonneg fun _ _ => ternaryBaseMass_nonneg _ _ _
    by_cases h : roleWord (a l) (a x) (a y) = b
    · exact (by simp [h,w])
    · simp only [h,ite_false]
      split <;> simp [hw]
  refine hle.trans_eq ?_
  fin_cases j
  · change (∑ x, ∑ y, ∑ l, if a l = b 0 then w l x y else 0) = _
    rw [sum3_rotate]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : a l = b 0 <;> simp [h,w,ternaryWord_first_marginal]
  · change (∑ x, ∑ y, ∑ l, if a x = b 1 then w l x y else 0) = _
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : a x = b 1 <;> simp [h,w,ternaryWord_middle_marginal]
  · change (∑ x, ∑ y, ∑ l, if a y = b 2 then w l x y else 0) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : a y = b 2 <;> simp [h,w,ternaryWord_last_marginal]
theorem selfTernaryCorr_cell_table {n : ℕ} {Y : Type*} [Fintype Y]
    (a : TWord n → Y) (m : Y → ℝ) :
    selfTernaryCorr (fun x => (m (a x) : ℂ)) =
      (↑(∑ b : Fin 3 → Y, jointTernaryCells a b * ∏ j : Fin 3, m (b j)) : ℂ) := by
  unfold selfTernaryCorr tensorCorr jointTernaryCells
  push_cast
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [sum4_move_first]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro l _
  symm
  rw [Finset.sum_eq_single (roleWord (a l) (a x) (a y))]
  · simp [roleWord,Fin.prod_univ_three]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
theorem levelApproximation_cell_table {ι : Type} {n : ι → ℕ}
    (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n) (i : ι) :
    selfTernaryCorr (levelApproximation mark A i) =
      (↑(∑ b : Fin 3 → A.Cells, jointTernaryCells (A.label i) b *
        ∏ j : Fin 3, cellMoment (tensorWordMass ternaryNoiseWeight)
          (fun x => if mark i x then 1 else 0) (A.label i) (b j) /
          cellMass (tensorWordMass ternaryNoiseWeight) (A.label i) (b j)) : ℂ) :=
  selfTernaryCorr_cell_table (A.label i)
    (cellMean (tensorWordMass ternaryNoiseWeight) (fun x => if mark i x then 1 else 0) (A.label i))
noncomputable def indicatorTableCount {ι : Type} {n : ι → ℕ} {l : Filter ι}
    (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n)
    (T : TableLimit l (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) A.label) (q : (Fin 3 → A.Cells) → ℝ) : ℂ :=
  (↑(∑ b : Fin 3 → A.Cells, q b * ∏ j : Fin 3, T.moments (b j) / T.masses (b j)) : ℂ)
theorem levelApproximation_tendsto_indicator_table {ι : Type} {n : ι → ℕ}
    {l : Filter ι} [l.NeBot] (mark : ∀ i, TWord (n i) → Bool) (A : CharacteristicLevel n)
    (T : TableLimit l (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) A.label)
    (q : (Fin 3 → A.Cells) → ℝ)
    (hq : ∀ b, Tendsto (fun i => jointTernaryCells (A.label i) b) l (𝓝 (q b))) :
    Tendsto (fun i => selfTernaryCorr (levelApproximation mark A i)) l
      (𝓝 (indicatorTableCount mark A T q)) := by
  let w (i : ι) := tensorWordMass (n := n i) ternaryNoiseWeight
  let f (i : ι) (x : TWord (n i)) : ℝ := if mark i x then 1 else 0
  have hbound (b : Fin 3 → A.Cells) : ∀ᶠ i in l, 0 ≤ jointTernaryCells (A.label i) b ∧
      ∀ j : Fin 3, jointTernaryCells (A.label i) b ≤ cellMass (w i) (A.label i) (b j) ∧
        0 ≤ cellMoment (w i) (f i) (A.label i) (b j) ∧
        cellMoment (w i) (f i) (A.label i) (b j) ≤ cellMass (w i) (A.label i) (b j) := by
    apply Filter.Eventually.of_forall
    intro i
    refine ⟨jointTernaryCells_nonneg _ _,fun j => ⟨jointTernaryCells_le_marginal _ _ _,?_⟩⟩
    exact cellMoment_mem (w i) (f i) _ (ternaryWordMass_mem (n i)).1
      (fun x => by unfold f; split <;> norm_num) (fun x => by unfold f; split <;> norm_num) _
  have H := tendsto_triple_table hq T.mass_tendsto T.moment_tendsto hbound
  exact ((Complex.continuous_ofReal.tendsto _).comp H).congr' (.of_forall fun i =>
    (levelApproximation_cell_table mark A i).symm)
end Green17.CharacteristicRefinement
end
section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17
open Classical
abbrev EmpiricalTernaryTriple (n : ℕ) := TWord n × TWord n × TWord n
noncomputable def empiricalTernaryWeight {n : ℕ} (z : EmpiricalTernaryTriple n) : ℝ :=
  productAtomMass (fun _ => ternaryBaseMass) z.1 z.2.1 z.2.2
theorem empiricalTernaryWeight_nonneg {n : ℕ} (z : EmpiricalTernaryTriple n) :
    0 ≤ empiricalTernaryWeight z := by
  unfold empiricalTernaryWeight productAtomMass
  exact Finset.prod_nonneg fun _ _ => ternaryBaseMass_nonneg _ _ _
theorem empiricalTernaryWeight_total (n : ℕ) :
    ∑ z : EmpiricalTernaryTriple n, empiricalTernaryWeight z = 1 := by
  simp only [Fintype.sum_prod_type, empiricalTernaryWeight]
  simp_rw [ternaryWord_first_marginal]
  exact (ternaryWordMass_mem n).2
noncomputable def tripleEmpiricalProbability {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : TWord n → Ω) : ProbabilityMeasure (Fin 3 → Ω) :=
  empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
    (empiricalTernaryWeight_total n) (fun z => roleWord (A z.1) (A z.2.1) (A z.2.2))
theorem tripleEmpiricalProbability_role {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : TWord n → Ω) (j : Fin 3) :
    (tripleEmpiricalProbability A).map (f := fun z => z j) (measurable_pi_apply j).aemeasurable =
      empiricalProbability (tensorWordMass ternaryNoiseWeight)
        (ternaryWordMass_mem n).1 (ternaryWordMass_mem n).2 A := by
  unfold tripleEmpiricalProbability
  rw [empiricalProbability_map _ _ _ _ _ (measurable_pi_apply j)]
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  let g (z : EmpiricalTernaryTriple n) := roleWord (A z.1) (A z.2.1) (A z.2.2) j
  change (empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
    (empiricalTernaryWeight_total n) g : Measure Ω) s =
      (empiricalProbability (tensorWordMass ternaryNoiseWeight)
        (ternaryWordMass_mem n).1 (ternaryWordMass_mem n).2 A : Measure Ω) s
  rw [empiricalProbability_apply _ _ _ _ hs,empiricalProbability_apply _ _ _ _ hs]
  congr 1
  simp only [Fintype.sum_prod_type, empiricalTernaryWeight, Function.comp_apply]
  fin_cases j
  · change (∑ l : TWord n, ∑ x : TWord n, ∑ y : TWord n,
       if A l ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) = _
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : A l ∈ s
    · simpa only [h,ite_true] using ternaryWord_first_marginal l
    · simp [h]
  · change (∑ l : TWord n, ∑ x : TWord n, ∑ y : TWord n,
       if A x ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : A x ∈ s
    · simpa only [h,ite_true] using
        (Finset.sum_comm.trans (ternaryWord_middle_marginal x))
    · simp [h]
  · change (∑ l : TWord n, ∑ x : TWord n, ∑ y : TWord n,
       if A y ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) = _
    have H (l : TWord n) : (∑ x : TWord n, ∑ y : TWord n,
        if A y ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0) =
        ∑ y : TWord n, ∑ x : TWord n,
          if A y ∈ s then productAtomMass (fun _ => ternaryBaseMass) l x y else 0 := Finset.sum_comm
    simp_rw [H]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : A y ∈ s
    · simpa only [h,ite_true] using (Finset.sum_comm.trans (ternaryWord_last_marginal y))
    · simp [h]
theorem tripleEmpiricalProbability_cell {n : ℕ} {Ω Y : Type*} [MeasurableSpace Ω]
    (A : TWord n → Ω) (a : Ω → Y) (b : Fin 3 → Y)
    (hb : MeasurableSet {z : Fin 3 → Ω | ∀ j, a (z j) = b j}) :
    (tripleEmpiricalProbability A : Measure (Fin 3 → Ω)).real {z | ∀ j, a (z j) = b j} =
      jointTernaryCells (a ∘ A) b := by
  change ((tripleEmpiricalProbability A : Measure (Fin 3 → Ω)) _).toReal = _
  unfold tripleEmpiricalProbability
  rw [empiricalProbability_toReal _ _ _ _ hb]
  simp only [Fintype.sum_prod_type, empiricalTernaryWeight, jointTernaryCells]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro l _
  have he : (∀ j, a (roleWord (A l) (A x) (A y) j) = b j) ↔
      roleWord ((a ∘ A) l) ((a ∘ A) x) ((a ∘ A) y) = b := by
    rw [funext_iff]
    exact forall_congr' fun j => by fin_cases j <;> rfl
  simp only [mem_ofPred_eq,he]
end Green17.CharacteristicRefinement
end
section
open MeasureTheory Set
open scoped Topology ENNReal BigOperators
namespace Green17.PhaseHaar
open Green17.CharacteristicRefinement Green17
theorem finiteEmpirical_apply_eq_measure_map {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (g : X → Y)
    (hμ : ∑ x, (μ : Measure X).real {x} = 1) :
    (empiricalProbability (fun x => (μ : Measure X).real {x})
      (fun _ => measureReal_nonneg) hμ g : Measure Y) = (μ : Measure X).map g := by
  classical
  apply Measure.ext
  intro s hs
  rw [empiricalProbability_apply _ _ _ _ hs,Measure.map_apply (measurable_of_finite g) hs]
  have h : ((μ : Measure X) (g ⁻¹' s)).toReal =
      ∑ x, if g x ∈ s then (μ : Measure X).real {x} else 0 := by
    classical
    let A := Finset.univ.filter (fun x : X => g x ∈ s)
    have hA : (A : Set X) = g ⁻¹' s := by ext x; simp [A]
    rw [← hA,← Measure.real,← sum_measureReal_singleton,Finset.sum_filter]
  rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]
theorem finiteWordEmpirical_apply_eq_measure_map {D Y : Type*} [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Y]
    (μ : Measure D) [IsProbabilityMeasure μ] (n : ℕ) (g : (Fin n → D) → Y) :
    (empiricalProbability (coordinateProductWeight (fun _ d => μ.real {d}))
      (fun _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg) (finitePi_weight_total μ) g : Measure Y) =
      (Measure.pi fun _ : Fin n => μ).map g := by
  let ρ : ProbabilityMeasure (Fin n → D) := ⟨Measure.pi (fun _ => μ),inferInstance⟩
  have h (x : Fin n → D) : (ρ : Measure (Fin n → D)).real {x} =
      coordinateProductWeight (fun _ d => μ.real {d}) x := by
    change ((Measure.pi (fun _ : Fin n => μ)) {x}).toReal = _
    rw [Measure.pi_singleton,ENNReal.toReal_prod]
    rfl
  have hρ : (∑ x, (ρ : Measure (Fin n → D)).real {x}) = 1 := by
    simp_rw [h]
    exact finitePi_weight_total μ
  have he := finiteEmpirical_apply_eq_measure_map ρ g hρ
  rw [← show (ρ : Measure (Fin n → D)).map g = (Measure.pi fun _ : Fin n => μ).map g from rfl,
    ← he]
  apply Measure.ext
  intro s hs
  have L := empiricalProbability_apply (coordinateProductWeight (fun (_ : Fin n) d => μ.real {d}))
    (fun _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg) (finitePi_weight_total μ) g hs
  have R := empiricalProbability_apply (fun x => (ρ : Measure (Fin n → D)).real {x})
    (fun _ => measureReal_nonneg) hρ g hs
  exact L.trans ((by simp_rw [h] : _ = _).trans R.symm)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
noncomputable def cascadePolynomial (j : (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) : TWord (N n) → ℂ :=
  ternaryDegreeProject ((characteristicCascadeStep U N mark ε hε base) j.1).D
    (cappedComplexObservation (fun _ => tensorWordMass ternaryNoiseWeight) (fun j : (CascadeWitnessIndex U N mark ε hε base) => ((cascadeWitnessData U N mark ε hε base) j).poly) j n)
noncomputable def cascadePhaseArray (j : (CascadeWitnessIndex U N mark ε hε base)) : Fin 3 → ScalarPhaseArray N :=
  phaseWitnessArray (fun j : (CascadeWitnessIndex U N mark ε hε base) => ((cascadeWitnessData U N mark ε hε base) j).phase) j
include invHyp in
theorem cascadePolynomial_eventually_eq (j : (CascadeWitnessIndex U N mark ε hε base)) :
    ∀ᶠ n in (U : Filter ℕ), cascadePolynomial N U mark ε hε base j n = ((cascadeWitnessData U N mark ε hε base) j).poly n := by
  have hE : ∀ᶠ n in (U : Filter ℕ), CharacteristicQuantization.energy
      (tensorWordMass ternaryNoiseWeight) (((cascadeWitnessData U N mark ε hε base) j).poly n) ≤ 1 := by
    filter_upwards [((cascadeWitnessData U N mark ε hε base) j).good] with n hn
    simpa only [CharacteristicQuantization.energy,norm_mul,wordProductTest,norm_prod,
      (((cascadeWitnessData U N mark ε hε base) j).phase n).property,Finset.prod_const_one,mul_one] using hn.2.2
  have H := cappedComplexObservation_eventually_eq (fun _ => tensorWordMass ternaryNoiseWeight)
      (fun j : (CascadeWitnessIndex U N mark ε hε base) => ((cascadeWitnessData U N mark ε hε base) j).poly) j hE
  filter_upwards [H,((cascadeWitnessData U N mark ε hε base) j).good] with n he hn
  unfold cascadePolynomial
  rw [he]
  exact ternaryDegreeProject_eq_of_high_zero _ _ hn.2.1
include invHyp in
theorem cascadePolynomial_high_zero (j : (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) (k : TWord (N n))
    (hk : ((characteristicCascadeStep U N mark ε hε base) j.1).D < ternaryWordDegree k) :
    complexTernaryCoeff (cascadePolynomial N U mark ε hε base j n) k = 0 :=
  ternaryDegreeProject_high_zero _ _ _ hk
include invHyp in
theorem cascadePolynomial_energy (j : (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) :
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (cascadePolynomial N U mark ε hε base j n) ≤ 1 :=
  (ternaryDegreeProject_energy_le _ _).trans (cappedComplexObservation_energy
    (fun _ => tensorWordMass ternaryNoiseWeight) (fun j : (CascadeWitnessIndex U N mark ε hε base) => ((cascadeWitnessData U N mark ε hε base) j).poly) j n)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
abbrev PhaseObservationIndex (W : Type*) := (W ⊕ W) ⊕ (W × ℕ)
noncomputable def cascadeObservation (t : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) :
    TWord (N n) → ℂ :=
  match t with
  | .inl (.inl j) => cascadePolynomial N U mark ε hε base j n
  | .inl (.inr j) => boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n
  | .inr (j,d) => ternaryDegreeProject d (boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n)
noncomputable def cascadeObservationDegree (t : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base)) : ℕ :=
  match t with
  | .inl (.inl j) => ((characteristicCascadeStep U N mark ε hε base) j.1).D
  | .inl (.inr _) => 0
  | .inr (_,d) => d
include invHyp in
theorem boundedWitnessPhase_energy (j : (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) :
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n) = 1 := by
  unfold CharacteristicQuantization.energy
  simpa only [boundedWitnessPhase_norm,one_pow,mul_one] using (ternaryWordMass_mem (N n)).2
include invHyp in
theorem cascadeObservation_energy (t : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) :
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (cascadeObservation N U mark ε hε base r t n) ≤ 1 := by
  rcases t with (j | j) | ⟨j,d⟩
  · exact cascadePolynomial_energy N U mark ε hε base j n
  · exact (boundedWitnessPhase_energy N U mark ε hε base r j n).le
  · exact (ternaryDegreeProject_energy_le d _).trans
      (boundedWitnessPhase_energy N U mark ε hε base r j n).le
noncomputable abbrev CascadeCompPhase := phaseDual (phaseResonance (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport))
noncomputable def cascadeJointObservation
    (n : ℕ) (x : Fin (N n) → (ternaryPhaseSupport)) :
    (CascadeCompPhase N U mark ε hε base r × (Fin 3 → Bool)) ×
      (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3 → ℂ) :=
  ((wordPhase (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) n x, fun j => mark n (fun i => (x i).val j)),
    fun t => cascadeObservation N U mark ε hε base r t.1 n (fun i => (x i).val t.2))
noncomputable def cascadeJointEmpirical (n : ℕ) : ProbabilityMeasure
    ((CascadeCompPhase N U mark ε hε base r × (Fin 3 → Bool)) × (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3 → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure (ternaryPhaseSupport))).map
    (cascadeJointObservation N U mark ε hε base r n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩
include invHyp in
theorem exists_cascadeJointLimit : ∃ ν : ProbabilityMeasure
    ((CascadeCompPhase N U mark ε hε base r × (Fin 3 → Bool)) × (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3 → ℂ)),
    Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν) := by
  classical
  let μ : Measure (ternaryPhaseSupport) := ternaryPhaseProbability
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure (ternaryPhaseSupport)))
  let w n := coordinateProductWeight (fun (_ : Fin (N n)) p => μ.real {p})
  let Y := cascadeJointObservation N U mark ε hε base r
  let B n x := (Y n x).1
  let V (t : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) n x := (Y n x).2 t
  have hV (t) (n) : CharacteristicQuantization.energy (w n) (V t n) ≤ 1 := by
    unfold CharacteristicQuantization.energy
    change (∑ x, w n x * ‖cascadeObservation N U mark ε hε base r t.1 n
      (fun i => (x i).val t.2)‖^2) ≤ 1
    exact (weighted_role_pullback μ (fun x : (ternaryPhaseSupport) => x.val t.2)
      (ternaryPhaseProbability_uniform_role t.2)
      (fun u => ‖cascadeObservation N U mark ε hε base r t.1 n u‖^2)).le.trans
      (cascadeObservation_energy N U mark ε hε base r t.1 n)
  obtain ⟨ν,hν⟩ := exists_countable_capped_complex_observation_law U w
    (fun _ _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg)
    (fun _ => finitePi_weight_total μ) B V
  refine ⟨ν,hν.congr' (.of_forall fun n => ?_)⟩
  apply Subtype.ext
  change _ = (Measure.pi fun _ : Fin (N n) => μ).map (Y n)
  have hEq : (fun x => (B n x, fun t => cappedComplexObservation w V t n x)) = Y n := by
    funext x
    apply Prod.ext
    · rfl
    · funext t
      simp [cappedComplexObservation,hV,B,V]
  rw [hEq]
  exact finiteWordEmpirical_apply_eq_measure_map μ (N n) (Y n)
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17
theorem countableRealLaw_eq_of_characteristic {K : Type*}
    (μ ν : Measure (K → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : Finset K) (β : s → ℝ),
      (∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂μ) =
        ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂ν) :
    μ = ν := by
  classical
  apply countableObservation_measure_ext
  intro s
  let Q (x : K → ℝ) : EuclideanSpace ℝ s := toLp 2 (finiteObservation s x)
  let e := MeasurableEquiv.toLp 2 (s → ℝ)
  have hQ : Measurable Q := e.measurable.comp (measurable_finiteObservation s)
  have fm (ρ : Measure (K → ℝ)) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.map Q) := inferInstance
  have : IsFiniteMeasure (μ.map Q) := fm μ
  have : IsFiniteMeasure (ν.map Q) := fm ν
  have heq : μ.map Q = ν.map Q := by
    apply Measure.ext_of_charFun
    funext t
    have H (ρ : Measure (K → ℝ)) : charFun (ρ.map Q) t =
        ∫ x, smoothPhase 1 (∑ j : s, t j * x j.val) ∂ρ := by
      rw [charFun_apply, integral_map hQ.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards with x
      simp [Q, finiteObservation, smoothPhase, PiLp.inner_apply, mul_comm]
    rw [H μ,H ν,h s]
  have hh := congrArg (fun p : Measure (EuclideanSpace ℝ s) => p.map e.symm) heq
  simpa only [Measure.map_map e.symm.measurable hQ,show e.symm ∘ Q = finiteObservation s from
    funext fun x => e.symm_apply_apply (finiteObservation s x)] using hh
end Green17.CharacteristicRefinement
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17
theorem countableRealLaw_eq_of_characteristic_tendsto {K I : Type*} [Countable K]
    {l : Filter I} [l.NeBot] (μs : I → ProbabilityMeasure (K → ℝ))
    (μ : ProbabilityMeasure (K → ℝ)) (ν : Measure (K → ℝ)) [IsFiniteMeasure ν]
    (hμ : Tendsto μs l (𝓝 μ))
    (hν : ∀ (s : Finset K) (β : s → ℝ),
      Tendsto (fun i => ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂(μs i : Measure (K → ℝ)))
        l (𝓝 (∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂ν))) :
    (μ : Measure (K → ℝ)) = ν := by
  apply countableRealLaw_eq_of_characteristic
  intro s β
  let f : (K → ℝ) → ℂ := fun x => smoothPhase 1 (∑ j : s, β j * x j.val)
  have hf : Continuous f := by unfold f smoothPhase; fun_prop
  let g : BoundedContinuousFunction (K → ℝ) ℂ := ⟨⟨f,hf⟩,⟨2,fun x y => by
    rw [dist_eq_norm]
    simpa only [f,smoothPhase_norm,one_add_one_eq_two] using norm_sub_le (f x) (f y)⟩⟩
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ g
  exact tendsto_nhds_unique H (hν s β)
end Green17.CharacteristicRefinement
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
abbrev LowCascadeIndex (α : Type*) := α ⊕ (α × ℕ)
def lowCascadeSlot {α : Type*} : LowCascadeIndex α → PhaseObservationIndex α
  | .inl j => .inl (.inl j)
  | .inr j => .inr j
def cascadeLowComplex {α : Type*} (z : PhaseObservationIndex α × Fin 3 → ℂ)
    (j : LowCascadeIndex α × Fin 3) : ℂ := z (lowCascadeSlot j.1,j.2)
def cascadeLowReal {α : Type*} (z : PhaseObservationIndex α × Fin 3 → ℂ)
    (j : (LowCascadeIndex α × Bool) × Fin 3) : ℝ :=
  if j.1.2 then (cascadeLowComplex z (j.1.1,j.2)).im else (cascadeLowComplex z (j.1.1,j.2)).re
theorem continuous_cascadeLowReal {α : Type*} : Continuous (cascadeLowReal (α := α)) := by
  apply continuous_pi
  intro j
  rw [show (fun x => cascadeLowReal x j) = (if j.1.2 then Complex.im else Complex.re) ∘
    (fun x : PhaseObservationIndex α × Fin 3 → ℂ => x (lowCascadeSlot j.1.1,j.2)) from by
      funext x; by_cases h : j.1.2 = true <;> simp [cascadeLowReal,cascadeLowComplex,h]]
  exact (by split <;> fun_prop : Continuous (if j.1.2 then Complex.im else Complex.re)).comp (continuous_apply _)
set_option maxHeartbeats 2400000 in
include invHyp termHyp in
theorem cascadeLowTerminalLaw_eq
    (hN : ∀ i, 0 < N i) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    ∃ (ξ : ProbabilityMeasure (ℕ → ℝ))
      (Z : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool → ResidualWord false → ℝ),
      ξ ∈ catalogueLaws.exists.choose ∧
      (∀ j, Measurable (Z j)) ∧
      (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map (cascadeLowReal ∘ Prod.snd) =
        (((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw).map
          (fun (x : JointRawResidualSpace) (j : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3)) => Z j.1 (fullTernaryTerminalRead j.2 x))) := by
  classical
  let d (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base)) := cascadeObservationDegree N U mark ε hε base (lowCascadeSlot j)
  let g (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base)) := (cascadeObservation N U mark ε hε base r) (lowCascadeSlot j)
  have hDegree (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base)) (i) (k) (h : d j < ternaryWordDegree k) :
      complexTernaryCoeff (g j i) k = 0 := by
    rcases j with j | ⟨j,e⟩
    · exact cascadePolynomial_high_zero N U mark ε hε base j i k h
    · exact ternaryDegreeProject_high_zero e (boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j i) k h
  have hE (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base)) (i) : CharacteristicQuantization.energy
      (tensorWordMass ternaryNoiseWeight) (g j i) ≤ 1 :=
    cascadeObservation_energy N U mark ε hε base r (lowCascadeSlot j) i
  obtain ⟨ξ,Z,hξ,hZ,hTest⟩ := exists_originalTernary_terminalLaw N hN U hU hGrow
    (encodedComplexWitnessCoefficients g) (encodedComplexWitnessDegrees d)
    (encodedComplexWitnessCoefficients_high_zero g d hDegree) (fun _ => 1) (fun _ => by norm_num)
    (encodedComplexWitnessCoefficients_energy g hE)
  let Z' (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) := Z (Encodable.encode j)
  let q : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) → (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ) := cascadeLowReal ∘ Prod.snd
  let Y (x : JointRawResidualSpace) (j : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3)) := Z' j.1 (fullTernaryTerminalRead j.2 x)
  let η := ((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw).map Y
  let hq : Continuous q := continuous_cascadeLowReal.comp continuous_snd
  have hμ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν hq
  refine ⟨ξ,Z',hξ,fun j => hZ _,?_⟩
  change (ν.map hq.measurable.aemeasurable).val = η
  apply countableRealLaw_eq_of_characteristic_tendsto _ (ν.map hq.measurable.aemeasurable) η hμ
  intro s β
  let emb : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) ↪ ℕ × Fin 3 :=
    ⟨fun j => (Encodable.encode j.1,j.2),fun a b h =>
      Prod.ext (Encodable.encode_injective (congrArg (Prod.fst : ℕ × Fin 3 → ℕ) h)) (congrArg (Prod.snd : ℕ × Fin 3 → Fin 3) h)⟩
  let S' := s.map emb
  let e : s ≃ S' := Finset.equivMap emb s
  let β' : S' → ℝ := β ∘ e.symm
  have ene (j : s) : (e j).val = emb j.val := rfl
  have hβ (j : s) : β' (e j) = β j := by simp [β']
  have hmono := hTest S' β' 1
  have ht₀ : Continuous (fun x : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ => smoothPhase 1 (∑ j : s, β j * x j.val)) := by
    unfold smoothPhase
    fun_prop
  have H (n : ℕ) : hybridCharacteristic (fun _ : Fin (N n) => false)
      (fun j : S' => encodedComplexWitnessCoefficients g j.val.1 n)
      (fun j : S' => j.val.2) β' 1 =
      ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val)
        ∂(((cascadeJointEmpirical N U mark ε hε base r n).map hq.measurable.aemeasurable : ProbabilityMeasure _) : Measure (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ)) := by
    change _ = ∫ x, _ ∂(((cascadeJointEmpirical N U mark ε hε base r n) : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map q)
    rw [integral_map hq.measurable.aemeasurable ht₀.measurable.aestronglyMeasurable]
    rw [show (cascadeJointEmpirical N U mark ε hε base r n : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) =
      (Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map
        (cascadeJointObservation N U mark ε hε base r n) from rfl]
    have ht : Continuous (fun x : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) => smoothPhase 1 (∑ j : s, β j * q x j.val)) := by
      unfold smoothPhase
      fun_prop
    rw [integral_map (measurable_of_finite _).aemeasurable ht.measurable.aestronglyMeasurable]
    unfold hybridCharacteristic
    change (∫ x, _ ∂(Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure ternaryPhaseSupport))) =
      ∫ x, _ ∂(Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    symm
    apply Fintype.sum_equiv e
    intro j
    rw [hβ,ene]
    change β j * (if j.val.1.2 then (g j.val.1.1 n _).im else (g j.val.1.1 n _).re) =
      β j * jointHybridPolynomial (fun _ : Fin (N n) => false) j.val.2 (encodedComplexWitnessCoefficients g
        (Encodable.encode j.val.1) n) x
    rw [encodedComplexWitnessCoefficients_read]
    rfl
  have hY : Measurable Y := measurable_pi_iff.mpr fun j =>
    (hZ _).comp ((measurable_coordinateRelabel _).prodMap measurable_id |>.comp
      (measurable_id.prodMap (measurable_rawWordRole _)))
  have hLim : (∫ x, smoothPhase 1 (∑ j : S',
      β' j * Z j.val.1 (fullTernaryTerminalRead j.val.2 x))
          ∂((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw)) =
      ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂η := by
    unfold η
    rw [integral_map hY.aemeasurable ht₀.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    symm
    apply Fintype.sum_equiv e
    intro j
    rw [hβ,ene]
    rfl
  rw [hLim] at hmono
  exact hmono.congr' (.of_forall H)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
noncomputable def boundedPhaseApproxDist {α : Type*} (j : α) (a : Fin 3)
    (d : ℕ) (z : PhaseObservationIndex α × Fin 3 → ℂ) : ℝ :=
  min 1 (dist (z (.inl (.inr j),a)) (z (.inr (j,d),a)))
theorem continuous_boundedPhaseApproxDist {α : Type*} (j : α) (a : Fin 3) (d : ℕ) :
    Continuous (boundedPhaseApproxDist j a d) := by
  unfold boundedPhaseApproxDist
  fun_prop
include invHyp in
theorem cascadeBoundedPhaseApproxDist_limit
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν))
    (j : (CascadeWitnessIndex U N mark ε hε base)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d (a : Fin 3),
      (∫ z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)), boundedPhaseApproxDist j a d z.2 ∂(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))) ≤
        Real.sqrt (((2*Real.pi)^2*B)/((d : ℝ)+1)) := by
  obtain ⟨B,hB,hE⟩ := boundedPhaseFamily_eventually_energy U (cascadePhaseArray N U mark ε hε base) r j
  refine ⟨B,hB,?_⟩
  intro d a
  let f : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) → ℝ := fun z => boundedPhaseApproxDist j a d z.2
  have hfc : Continuous f := (continuous_boundedPhaseApproxDist j a d).comp continuous_snd
  have hf0 (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) : 0 ≤ f z := le_min zero_le_one dist_nonneg
  have hf1 (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) : f z ≤ 1 := min_le_left _ _
  let g : BoundedContinuousFunction (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) ℝ := ⟨⟨f,hfc⟩,⟨2,fun x y => by
    change dist (f x) (f y) ≤ 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hf0 x,hf1 x,hf0 y,hf1 y]⟩⟩
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν g
  refine le_of_tendsto hT ?_
  filter_upwards [hE] with n hn
  let μ : Measure (ternaryPhaseSupport) := ternaryPhaseProbability
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure (ternaryPhaseSupport)))
  let p := boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n
  let w := tensorWordMass (n := N n) ternaryNoiseWeight
  let E := fun x => dist (p x) (ternaryDegreeProject d p x)
  change (∫ z, f z ∂((Measure.pi fun _ : Fin (N n) => μ).map
    (cascadeJointObservation N U mark ε hε base r n))) ≤ _
  rw [integral_map (measurable_of_finite _).aemeasurable hfc.measurable.aestronglyMeasurable,
    finitePi_integral_eq_weight_sum μ]
  have he : (fun x : Fin (N n) → (ternaryPhaseSupport) => f (cascadeJointObservation N U mark ε hε base r n x)) =
      fun x => (min 1 ∘ E) (fun i => (x i).val a) := by
    funext x
    rfl
  have hp : (∑ x : Fin (N n) → (ternaryPhaseSupport), coordinateProductWeight (fun _ d => μ.real {d}) x *
      f (cascadeJointObservation N U mark ε hε base r n x)) =
      ∑ x, w x * min 1 (E x) :=
    weighted_role_pullback μ (fun x : (ternaryPhaseSupport) => x.val a) (ternaryPhaseProbability_uniform_role a) (min 1 ∘ E)
  calc
    _ = ∑ x, w x * min 1 (E x) := hp
    _ ≤ ∑ x, w x * E x := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (min_le_right _ _) ((ternaryWordMass_mem (N n)).1 x)
    _ ≤ Real.sqrt (∑ x, w x * (E x)^2) :=
      weighted_mean_le_sqrt_second w E (ternaryWordMass_mem (N n)).1 (ternaryWordMass_mem (N n)).2
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      simp only [E,dist_eq_norm]
      have hAnchor := boundedWitnessPhase_anchor U (cascadePhaseArray N U mark ε hε base) r (fun a => phaseWitnessArray_anchor _ a) j
      refine (ternaryCircle_phase_l2_projection_error
        (fun i a' => boundedPhaseFamily U (cascadePhaseArray N U mark ε hε base) r j a' n i) 0
        (fun i => congrFun (congrFun hAnchor n) i) d).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) (by positivity)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Green17.PhaseHaar
noncomputable def complexPathLimit (x : ℕ → ℂ) : ℂ := by
  classical
  exact if h : CauchySeq x then (cauchySeq_tendsto_of_complete h).choose else 0
theorem complexPathLimit_eq_of_tendsto {x : ℕ → ℂ} {a : ℂ} (h : Tendsto x atTop (𝓝 a)) :
    complexPathLimit x = a := by
  have hc := h.cauchySeq
  unfold complexPathLimit
  rw [dif_pos hc]
  exact tendsto_nhds_unique (cauchySeq_tendsto_of_complete hc).choose_spec h
theorem measurableSet_complexPathCauchy : MeasurableSet {x : ℕ → ℂ | CauchySeq x} := by
  let R (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have h0 : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hEq : {x : ℕ → ℂ | CauchySeq x} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≤ n), {x | dist (x n) (x m) < R k} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
    rw [Metric.cauchySeq_iff']
    exact ⟨fun h k => h (R k) (hR k),fun h ε hε => by
      obtain ⟨k,hk⟩ := (h0.eventually (gt_mem_nhds hε)).exists
      obtain ⟨m,hm⟩ := h k
      exact ⟨m,fun n hn => (hm n hn).trans hk⟩⟩
  rw [hEq]
  exact .iInter fun k => .iUnion fun m => .iInter fun n => .iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply n).dist (measurable_pi_apply m)) measurable_const
theorem measurable_complexPathLimit : Measurable complexPathLimit := by
  classical
  let B := {x : ℕ → ℂ | CauchySeq x}
  let f (n : ℕ) := B.piecewise (fun x : ℕ → ℂ => x n) (fun _ => 0)
  refine measurable_of_tendsto_metrizable (f := f) (fun n =>
    (measurable_pi_apply n).piecewise measurableSet_complexPathCauchy measurable_const) ?_
  rw [tendsto_pi_nhds]
  intro x
  by_cases hx : CauchySeq x
  · have hx' : x ∈ B := hx
    simpa only [f,Set.piecewise_eq_of_mem B _ _ hx',complexPathLimit,dif_pos hx] using
      (cauchySeq_tendsto_of_complete hx).choose_spec
  · have hx' : x ∉ B := hx
    simpa only [f,Set.piecewise_eq_of_notMem B _ _ hx',complexPathLimit,dif_neg hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
theorem ae_complexPathLimit_of_summable_clipped {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : ℕ → Ω → ℂ) (g : Ω → ℂ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∑' n, ENNReal.ofReal (∫ x, min 1 (dist (g x) (f n x)) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, complexPathLimit (fun n => f n x) = g x := by
  let d (n : ℕ) (x : Ω) : ℝ := min 1 (dist (g x) (f n x))
  have hd (n : ℕ) : Measurable (d n) := measurable_const.min (hg.dist (hf n))
  have h0 (n : ℕ) (x : Ω) : 0 ≤ d n x := le_min zero_le_one dist_nonneg
  have h1 (n : ℕ) (x : Ω) : d n x ≤ 1 := min_le_left _ _
  have hi (n : ℕ) : Integrable (d n) μ := Integrable.of_bound (hd n).aestronglyMeasurable 1 <|
    .of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 n x)]; exact h1 n x
  have hEq (n : ℕ) : (∫⁻ x, ENNReal.ofReal (d n x) ∂μ) = ENNReal.ofReal (∫ x, d n x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (h0 n))).symm
  have hfin : (∫⁻ x, ∑' n, ENNReal.ofReal (d n x) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hd n).ennreal_ofReal.aemeasurable)]
    simpa only [hEq] using h
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun n => (hd n).ennreal_ofReal) hfin] with x hx
  apply complexPathLimit_eq_of_tendsto
  have H := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hD : Tendsto (fun n => d n x) atTop (𝓝 0) := by
    have H' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
    simpa only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (h0 _ x)] using H'
  rw [tendsto_iff_dist_tendsto_zero]
  apply (hD.congr' ?_)
  filter_upwards [hD.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have he : dist (g x) (f n x) < 1 := by
    by_contra! hh
    exact (not_lt_of_ge (by simpa [d,min_eq_left hh] : 1 ≤ d n x)) hn
  change min 1 (dist (g x) (f n x)) = dist (f n x) (g x)
  rw [min_eq_right he.le,dist_comm]
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
include invHyp in
theorem exists_cascadeBoundedPhaseReadout
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    ∃ d : (CascadeWitnessIndex U N mark ε hε base) → ℕ → ℕ, ∀ᵐ z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) ∂(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))), ∀ (j : (CascadeWitnessIndex U N mark ε hε base)) (a : Fin 3),
      complexPathLimit (fun m => z.2 (.inr (j,d j m),a)) = z.2 (.inl (.inr j),a) := by
  have H (j : (CascadeWitnessIndex U N mark ε hε base)) := cascadeBoundedPhaseApproxDist_limit N U mark ε hε base r ν hν j
  choose B hB hE using H
  let A (j : (CascadeWitnessIndex U N mark ε hε base)) := (2*Real.pi)^2 * B j
  let w (m : ℕ) := (1/2 : ℝ)^m
  have hw (m : ℕ) : 0 < w m := by unfold w; positivity
  have hd (j : (CascadeWitnessIndex U N mark ε hε base)) (m : ℕ) : ∃ d : ℕ, Real.sqrt (A j / ((d : ℝ)+1)) ≤ w m := by
    obtain ⟨d,hd⟩ := exists_nat_gt (A j / (w m)^2)
    refine ⟨d,(Real.sqrt_le_iff).mpr ⟨(hw m).le,?_⟩⟩
    apply (div_le_iff₀ (by positivity : 0 < (d : ℝ)+1)).mpr
    have H := (div_lt_iff₀ (sq_pos_of_pos (hw m))).mp hd
    nlinarith [sq_nonneg (w m)]
  choose d hd using hd
  refine ⟨d,?_⟩
  simp only [ae_all_iff]
  intro j a
  let f (m : ℕ) (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) := z.2 (.inr (j,d j m),a)
  let g (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) := z.2 (.inl (.inr j),a)
  have hm (m : ℕ) : Measurable (f m) := (measurable_pi_apply _).comp measurable_snd
  have hg : Measurable g := (measurable_pi_apply _).comp measurable_snd
  have hT (m : ℕ) : (∫ x, min 1 (dist (g x) (f m x)) ∂(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))) ≤ w m :=
    (hE j (d j m) a).trans (hd j m)
  apply ae_complexPathLimit_of_summable_clipped (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) f g hm hg
  have hsum : (∑' m, ENNReal.ofReal (w m)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (hw m).le)
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  exact ne_of_lt ((ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal (hT m)).trans_lt hsum.lt_top)
end Green17.PhaseHaar
end
section
open MeasureTheory Set
open scoped Topology ENNReal BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
def progressionCountingRole : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
def supportCountingTriple {n : ℕ} (x : Fin n → ternaryPhaseSupport) :
    EmpiricalTernaryTriple n :=
  (fun i => (x i).val 1,fun i => (x i).val 0,fun i => (x i).val 2)
theorem supportCountingTriple_injective {n : ℕ} :
    Function.Injective (supportCountingTriple (n := n)) := by
  intro x y h
  funext i
  apply Subtype.ext
  funext j
  fin_cases j
  · exact congrFun (congrArg (fun z : EmpiricalTernaryTriple n => z.2.1) h) i
  · exact congrFun (congrArg (fun z : EmpiricalTernaryTriple n => z.1) h) i
  · exact congrFun (congrArg (fun z : EmpiricalTernaryTriple n => z.2.2) h) i
theorem supportCountingTriple_mem_range_iff {n : ℕ} (z : EmpiricalTernaryTriple n) :
    z ∈ Set.range (supportCountingTriple (n := n)) ↔
      ∀ i, ternaryAtomSupport (z.2.1 i) (z.1 i) (z.2.2 i) := by
  constructor
  · rintro ⟨x,rfl⟩ i
    exact (x i).property
  · intro h
    let x (i : Fin n) : ternaryPhaseSupport := ⟨![z.2.1 i,z.1 i,z.2.2 i],h i⟩
    refine ⟨x,?_⟩
    rfl
theorem ternarySupportWords_countingTriple_law (n : ℕ) :
    (Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map
      supportCountingTriple =
    (empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
      (empiricalTernaryWeight_total n) id : Measure (EmpiricalTernaryTriple n)) := by
  classical
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro z
  let μ := Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)
  let L : EmpiricalTernaryTriple n → ℝ := empiricalTernaryWeight
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  change μ.real (supportCountingTriple ⁻¹' {z}) =
    ((empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
      (empiricalTernaryWeight_total n) id : Measure (EmpiricalTernaryTriple n)) {z}).toReal
  rw [empiricalProbability_toReal _ _ _ _ (measurableSet_singleton _)]
  simp only [id,mem_singleton_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h : ∀ i, ternaryAtomSupport (z.2.1 i) (z.1 i) (z.2.2 i)
  · obtain ⟨w,rfl⟩ := (supportCountingTriple_mem_range_iff z).mpr h
    rw [show supportCountingTriple ⁻¹' {supportCountingTriple w} = {w} from
      by ext x; exact supportCountingTriple_injective.eq_iff]
    change ((Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)) {w}).toReal = _
    rw [Measure.pi_singleton,ENNReal.toReal_prod]
    simp only [empiricalTernaryWeight,productAtomMass]
    apply Finset.prod_congr rfl
    intro i _
    rw [ternaryBaseMass,if_pos (h i)]
    exact ternaryPhaseProbability_atom (w i)
  · have hpre : supportCountingTriple ⁻¹' {z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ((supportCountingTriple_mem_range_iff z).mp ⟨x,hx⟩)
    rw [hpre,measureReal_empty]
    push Not at h
    obtain ⟨i,hi⟩ := h
    unfold empiricalTernaryWeight productAtomMass
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi
theorem ternarySupportWords_push_counting (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (B : TWord n → Ω) :
    (Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map
      (fun x j => B (fun i => (x i).val (progressionCountingRole j))) =
      (tripleEmpiricalProbability B : Measure (Fin 3 → Ω)) := by
  let q (z : EmpiricalTernaryTriple n) := roleWord (B z.1) (B z.2.1) (B z.2.2)
  have he : (fun (x : Fin n → ternaryPhaseSupport) (j : Fin 3) =>
        B (fun i => (x i).val (progressionCountingRole j))) = q ∘ supportCountingTriple := by
    funext x j
    fin_cases j <;> rfl
  rw [he,← Measure.map_map (measurable_of_finite q) (measurable_of_finite supportCountingTriple),
    ternarySupportWords_countingTriple_law]
  exact congrArg ProbabilityMeasure.toMeasure
    (empiricalProbability_map _ _ _ id q (measurable_of_finite _))
end Green17.PhaseHaar
end
section
open scoped Topology
namespace Green17.CharacteristicModel
open Filter MeasureTheory
variable {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Θ]
theorem condExp_mem_unit (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → ℝ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hg : Integrable g μ)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : ∀ᵐ x ∂μ, g x ≤ 1) :
    ∀ᵐ x ∂μ, 0 ≤ μ[g | m] x ∧ μ[g | m] x ≤ 1 := by
  have H := condExp_mono (m := m) hg (integrable_const (1 : ℝ)) (show g ≤ᵐ[μ] fun _ => 1 from h1)
  rw [condExp_const hm] at H
  filter_upwards [condExp_nonneg (m := m) h0,H] with x hx hy
  exact ⟨hx,hy⟩
theorem martingale_three_role_limit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (g : Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (r₀ r₁ r₂ : Θ → Ω)
    (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (hm₀ : ν.map r₀ = μ) (hm₁ : ν.map r₁ = μ) (hm₂ : ν.map r₂ = μ)
    (hg : Integrable g μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : ∀ᵐ x ∂μ, g x ≤ 1) :
    let H k := μ[g | ℱ k]
    let G := μ[g | ⨆ k, ℱ k]
    (∀ᵐ x ∂μ, 0 ≤ G x ∧ G x ≤ 1) ∧
    (∫ x, G x ∂μ) = ∫ x, g x ∂μ ∧
    Tendsto (fun k => ∫ x, H k (r₀ x) * H k (r₁ x) * H k (r₂ x) ∂ν) atTop
      (𝓝 (∫ x, G (r₀ x) * G (r₁ x) * G (r₂ x) ∂ν)) := by
  dsimp only
  have hsup : (⨆ k, ℱ k) ≤ mΩ := iSup_le fun k => ℱ.le k
  refine ⟨condExp_mem_unit μ g hsup hg h0 h1,integral_condExp hsup,?_⟩
  let H k : Ω → ℝ := μ[g | ℱ k]
  let G : Ω → ℝ := μ[g | ⨆ k, ℱ k]
  have pull {r : Θ → Ω} (hr : Measurable r) (hm : ν.map r = μ)
      {P : Ω → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂ν, P (r x) :=
    ae_of_ae_map hr.aemeasurable (hm ▸ hP)
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (G x)) :=
    tendsto_ae_condExp (ℱ := ℱ) g
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro k
    have hs : StronglyMeasurable (H k) := stronglyMeasurable_condExp.mono (ℱ.le k)
    exact (((hs.measurable.comp hr₀).mul (hs.measurable.comp hr₁)).mul
      (hs.measurable.comp hr₂)).aestronglyMeasurable
  · exact integrable_const 1
  · intro k
    have hK : ∀ᵐ x ∂μ, 0 ≤ H k x ∧ H k x ≤ 1 := condExp_mem_unit μ g (ℱ.le k) hg h0 h1
    filter_upwards [pull hr₀ hm₀ hK,pull hr₁ hm₁ hK,pull hr₂ hm₂ hK] with x hA hB hC
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hA.1 hB.1) hC.1)]
    exact (mul_le_of_le_one_right (mul_nonneg hA.1 hB.1) hC.2).trans
      ((mul_le_of_le_one_right hA.1 hB.2).trans hA.2)
  · filter_upwards [pull hr₀ hm₀ hconv,pull hr₁ hm₁ hconv,pull hr₂ hm₂ hconv] with x hA hB hC
    exact (hA.mul hB).mul hC
end Green17.CharacteristicModel
end
section
open scoped Topology BigOperators
namespace Green17.CharacteristicModel
open Filter Set MeasureTheory
open Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
noncomputable def modelCellMean {Y : Type*} (μ : Measure Ω) (a : Ω → Y)
    (mark : Set Ω) (y : Y) : ℝ :=
  μ.real ((a ⁻¹' {y}) ∩ mark) / μ.real (a ⁻¹' {y})
theorem modelCellMean_mem {Y : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (mark : Set Ω) (y : Y) :
    0 ≤ modelCellMean μ a mark y ∧ modelCellMean μ a mark y ≤ 1 :=
  CharacteristicRefinement.cell_ratio_mem measureReal_nonneg (measureReal_mono inter_subset_left)
theorem modelCellMean_balance {Y : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (mark : Set Ω) (y : Y) :
    μ.real (a ⁻¹' {y}) * modelCellMean μ a mark y = μ.real ((a ⁻¹' {y}) ∩ mark) := by
  let p := μ.real (a ⁻¹' {y})
  let m := μ.real ((a ⁻¹' {y}) ∩ mark)
  change p*(m/p) = m
  by_cases hp : p = 0
  · have hm : m = 0 := le_antisymm (hp ▸ measureReal_mono inter_subset_left) measureReal_nonneg
    simp [hm]
  · field_simp
private theorem integral_cell_sum {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (ha : Measurable a) (v : Y → ℝ) (s : Set Ω) :
    (∫ x in s, v (a x) ∂μ) = ∑ y, (μ.restrict s).real (a ⁻¹' {y}) * v y := by
  have he (x : Ω) : v (a x) = ∑ y : Y, (a ⁻¹' {y}).indicator (fun _ => v y) x := by
    symm
    rw [Finset.sum_eq_single (a x)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => (integrable_const (v y)).indicator
    ((measurableSet_singleton y).preimage ha))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_indicator_const _ ((measurableSet_singleton y).preimage ha),smul_eq_mul]
private theorem integral_mark_cell_sum {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (ha : Measurable a) (mark s : Set Ω) (hmark : MeasurableSet mark) :
    (∫ x in s, mark.indicator (fun _ => (1 : ℝ)) x ∂μ) =
      ∑ y, (μ.restrict s).real ((a ⁻¹' {y}) ∩ mark) := by
  have he (x : Ω) : mark.indicator (fun _ => (1 : ℝ)) x =
      ∑ y : Y, ((a ⁻¹' {y}) ∩ mark).indicator (fun _ => (1 : ℝ)) x := by
    symm
    rw [Finset.sum_eq_single (a x)]
    · by_cases hx : x ∈ mark <;> simp [hx]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => (integrable_const (1 : ℝ)).indicator
    (((measurableSet_singleton y).preimage ha).inter hmark))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_indicator_const _ (((measurableSet_singleton y).preimage ha).inter hmark),smul_eq_mul,mul_one]
theorem modelCellMean_ae_eq_condExp {Y : Type*} [Fintype Y] [mY : MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (ha : Measurable a) (mark : Set Ω) (hmark : MeasurableSet mark) :
    (fun x => modelCellMean μ a mark (a x)) =ᵐ[μ]
      μ[mark.indicator (fun _ => (1 : ℝ)) | mY.comap a] := by
  have hm : mY.comap a ≤ mΩ := ha.comap_le
  have hv : Measurable (modelCellMean μ a mark) := measurable_of_countable _
  have hvSmall : @Measurable Ω ℝ (mY.comap a) _ (fun x => modelCellMean μ a mark (a x)) :=
    hv.comp (fun _ hs => MeasurableSpace.measurableSet_comap.mpr ⟨_,hs,rfl⟩)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hmark)
    (fun _ _ _ => ?_) (fun s hs _ => ?_) hvSmall.stronglyMeasurable.aestronglyMeasurable
  · exact (Integrable.of_bound (hv.comp ha).aestronglyMeasurable 1 <| .of_forall fun x => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (modelCellMean_mem μ a mark (a x)).1]
      exact (modelCellMean_mem μ a mark (a x)).2).integrableOn
  · rw [integral_cell_sum μ a ha, integral_mark_cell_sum μ a ha mark s hmark]
    obtain ⟨B,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    apply Finset.sum_congr rfl
    intro y _
    have hCell := (measurableSet_singleton y).preimage ha
    rw [measureReal_restrict_apply hCell, measureReal_restrict_apply (hCell.inter hmark)]
    by_cases hy : y ∈ B
    · have he : (a ⁻¹' {y}) ∩ a ⁻¹' B = a ⁻¹' {y} := by
        ext x
        simp only [mem_inter_iff,mem_preimage,mem_singleton_iff]
        exact and_iff_left_of_imp (fun h => h.symm ▸ hy)
      have ht : ((a ⁻¹' {y}) ∩ mark) ∩ a ⁻¹' B = (a ⁻¹' {y}) ∩ mark := by
        rw [inter_right_comm,he]
      rw [he,ht,modelCellMean_balance]
    · have he : (a ⁻¹' {y}) ∩ a ⁻¹' B = ∅ := by
        ext x
        simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
        exact fun h => hy (h.1 ▸ h.2)
      have ht : ((a ⁻¹' {y}) ∩ mark) ∩ a ⁻¹' B = ∅ := by
        rw [inter_right_comm,he,empty_inter]
      simp [he,ht]
theorem modelCellMean_three_role_table {Θ Y : Type*} [MeasurableSpace Θ] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure Ω) (ν : Measure Θ) [IsFiniteMeasure ν]
    (a : Ω → Y) (ha : Measurable a) (mark : Set Ω)
    (r₀ r₁ r₂ : Θ → Ω) (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂) :
    let Q (x : Θ) : Fin 3 → Y :=
      CharacteristicRefinement.roleWord (a (r₀ x)) (a (r₁ x)) (a (r₂ x))
    (∫ x, modelCellMean μ a mark (a (r₀ x)) * modelCellMean μ a mark (a (r₁ x)) *
      modelCellMean μ a mark (a (r₂ x)) ∂ν) =
      ∑ b : Fin 3 → Y, ν.real (Q ⁻¹' {b}) * ∏ j : Fin 3, modelCellMean μ a mark (b j) := by
  dsimp only
  let Q (x : Θ) : Fin 3 → Y :=
    CharacteristicRefinement.roleWord (a (r₀ x)) (a (r₁ x)) (a (r₂ x))
  have hQ : Measurable Q := by
    apply measurable_pi_iff.mpr
    intro j
    fin_cases j
    · exact ha.comp hr₀
    · exact ha.comp hr₁
    · exact ha.comp hr₂
  have H := integral_cell_sum ν Q hQ
    (fun b => ∏ j : Fin 3, modelCellMean μ a mark (b j)) Set.univ
  simpa [Q,CharacteristicRefinement.roleWord,Fin.prod_univ_three] using H
end Green17.CharacteristicModel
end
section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace Green17.CharacteristicModel
open Green17 CharacteristicRefinement AtomFreeGrid
open Classical
theorem levelApproximation_of_joint_marked
    {ι : Type} {n : ι → ℕ} {l : Filter ι} [l.NeBot]
    (mark : ∀ i, TWord (n i) → Bool) (C : CharacteristicLevel n)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [BorelSpace (X × Bool)] [OpensMeasurableSpace (Fin 3 → X × Bool)]
    [HasOuterApproxClosed (X × Bool)] [HasOuterApproxClosed (Fin 3 → X × Bool)]
    [MeasurableSpace C.Cells] [MeasurableSingletonClass C.Cells]
    (obs : ∀ i, TWord (n i) → X) (a : X → C.Cells) (ha : Measurable a)
    (he : ∀ᶠ i in l, ∀ x, a (obs i x) = C.label i x)
    (μ : ProbabilityMeasure (X × Bool)) (ν : ProbabilityMeasure (Fin 3 → X × Bool))
    (hν : Tendsto (fun i => tripleEmpiricalProbability (fun x => (obs i x,mark i x))) l (𝓝 ν))
    (hRole : ∀ j, ν.map (f := fun z => z j) (measurable_pi_apply j).aemeasurable = μ)
    (hCell : ∀ b : C.Cells, (μ : Measure (X × Bool)) (frontier ((a ∘ Prod.fst) ⁻¹' {b})) = 0) :
    Tendsto (fun i => selfTernaryCorr (levelApproximation mark C i)) l
      (𝓝 (Complex.ofReal (∫ z : Fin 3 → X × Bool,
        modelCellMean μ (a ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a (z 0).1) *
        modelCellMean μ (a ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a (z 1).1) *
        modelCellMean μ (a ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a (z 2).1) ∂(ν : Measure _)))) := by
  let Ω := X × Bool
  let F (i : ι) (x : TWord (n i)) : Ω := (obs i x,mark i x)
  let b : Ω → C.Cells := a ∘ Prod.fst
  have hb : Measurable b := ha.comp measurable_fst
  have hMarg : Tendsto (fun i => empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (n i)).1 (ternaryWordMass_mem (n i)).2 (F i)) l (𝓝 μ) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν (continuous_apply (0 : Fin 3))
    rw [hRole 0] at h
    exact h.congr' (.of_forall fun i => tripleEmpiricalProbability_role (F i) 0)
  have hEmp : ∀ᶠ i in l, (fun x => b (F i x)) = C.label i := he.mono fun _ hi => funext hi
  let T := tableLimit_of_marked_empirical (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
    (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
    F b Prod.snd continuous_snd μ hMarg
      (fun y => (measurableSet_singleton y).preimage hb) hCell
  let T' : TableLimit l (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) C.label := {
    masses := T.masses
    moments := T.moments
    mass_tendsto := fun y => (T.mass_tendsto y).congr' (hEmp.mono fun _ hi => by rw [hi])
    moment_tendsto := fun y => (T.moment_tendsto y).congr' (hEmp.mono fun _ hi => by rw [hi]) }
  let Q (d : Fin 3 → C.Cells) : Set (Fin 3 → Ω) := {z | ∀ j, b (z j) = d j}
  have hQ (d : Fin 3 → C.Cells) : MeasurableSet (Q d) := by
    rw [show Q d = ⋂ j, (fun (z : Fin 3 → Ω) => z j) ⁻¹' (b ⁻¹' {d j}) from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => ((measurableSet_singleton _).preimage hb).preimage (measurable_pi_apply j)
  have hn (d : Fin 3 → C.Cells) : (ν : Measure (Fin 3 → Ω)) (frontier (Q d)) = 0 := by
    rw [show Q d = ⋂ j, (fun (z : Fin 3 → Ω) => z j) ⁻¹' (b ⁻¹' {d j}) from Set.ofPred_forall _]
    let E (j : Fin 3) := (fun (z : Fin 3 → Ω) => z j) ⁻¹' (b ⁻¹' {d j})
    change (ν : Measure _) (frontier (⋂ j, E j)) = 0
    rw [show (⋂ j, E j) = ⋂ j ∈ (Finset.univ : Finset (Fin 3)), E j from by simp]
    apply null_frontier_finset_inter
    intro j _
    let p : (Fin 3 → Ω) → Ω := fun z => z j
    have hp : Continuous p := continuous_apply j
    apply measure_mono_null (hp.frontier_preimage_subset _)
    rw [← Measure.map_apply hp.measurable measurableSet_frontier,← ProbabilityMeasure.toMeasure_map ν hp.measurable.aemeasurable,
      show ν.map hp.measurable.aemeasurable = μ from hRole j]
    exact hCell _
  have hCount (d : Fin 3 → C.Cells) : Tendsto (fun i => jointTernaryCells (C.label i) d) l
      (𝓝 ((ν : Measure (Fin 3 → Ω)).real (Q d))) := by
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν (hn d)
    have H' := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure (Fin 3 → Ω)) (Q d))).comp H
    apply H'.congr'
    filter_upwards [hEmp] with i hi
    have h := tripleEmpiricalProbability_cell (F i) b d (hQ d)
    rwa [show b ∘ F i = C.label i from hi] at h
  have hMain := levelApproximation_tendsto_indicator_table mark C T' _ hCount
  convert hMain using 2
  congr 1
  have Htab := modelCellMean_three_role_table (μ : Measure Ω) (ν : Measure (Fin 3 → Ω))
    b hb (Prod.snd ⁻¹' ({true} : Set Bool)) (fun z => z 0) (fun z => z 1) (fun z => z 2)
    (measurable_pi_apply _) (measurable_pi_apply _) (measurable_pi_apply _)
  refine Htab.trans ?_
  apply Finset.sum_congr rfl
  intro d _
  have hr : ((fun z : Fin 3 → Ω => roleWord (b (z 0)) (b (z 1)) (b (z 2))) ⁻¹' {d}) = Q d := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Q,Set.mem_ofPred_eq,funext_iff]
    exact forall_congr' fun j => by fin_cases j <;> rfl
  rw [hr]
  try simp only [T', T, tableLimit_of_marked_empirical, modelCellMean, measureReal_def]
  try rfl
end Green17.CharacteristicModel
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
noncomputable def modifiedCascadeWitness (n : ℕ) (w : TWord (N n)) (j : (CascadeWitnessIndex U N mark ε hε base)) : ℂ :=
  cascadePolynomial N U mark ε hε base j n w *
    ∏ i, (AddCircle.toCircle ((cascadePhaseArray N U mark ε hε base) j (w i) n i) : ℂ)
include invHyp in
theorem modifiedCascadeWitness_eventually (j : (CascadeWitnessIndex U N mark ε hε base)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ w, modifiedCascadeWitness N U mark ε hε base n w j = ((cascadeWitnessData U N mark ε hε base) j).value n w := by
  filter_upwards [cascadePolynomial_eventually_eq N U mark ε hε base j,((cascadeWitnessData U N mark ε hε base) j).good] with n hN hW w
  unfold modifiedCascadeWitness CharacteristicWitnessData.value wordProductTest
  rw [hN]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact phaseWitnessArray_eval _ j n hW.1 i (w i)
include invHyp in
theorem modifiedCascadeLabel_eventually (k : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), ∀ w,
      cascadeEvaluate U N mark ε hε base (base.label n w)
        (modifiedCascadeWitness N U mark ε hε base n w) k = ((characteristicCascade U N mark ε hε base) k).label n w := by
  induction k with
  | zero => exact .of_forall fun _ _ => rfl
  | succ k ih =>
    let Q := (characteristicCascadeStep U N mark ε hε base) k
    have H : ∀ᶠ n in (U : Filter ℕ), ∀ j : Fin Q.r, ∀ w,
        modifiedCascadeWitness N U mark ε hε base n w ⟨k,j⟩ = (Q.part.witness j).value n w :=
      Filter.eventually_all.mpr fun j => modifiedCascadeWitness_eventually N U mark ε hε base ⟨k,j⟩
    filter_upwards [ih,H] with n hn hW w
    change Q.part.evaluate _ (cascadeEvaluate U N mark ε hε base (base.label n w)
      (modifiedCascadeWitness N U mark ε hε base n w) k) _ = Q.part.label _ ((characteristicCascade U N mark ε hε base) k).label n w
    rw [hn w,show (fun j : Fin Q.r => modifiedCascadeWitness N U mark ε hε base n w ⟨k,j⟩) =
      (fun j => (Q.part.witness j).value n w) from funext fun j => hW j w]
    exact Q.part.evaluate_empirical _ ((characteristicCascade U N mark ε hε base) k).label n w
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
noncomputable def cascadeRoleReadout (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) (p : Fin 3) (j : (CascadeWitnessIndex U N mark ε hε base)) : ℂ :=
  z.2 (.inl (.inl j),p) *
    (witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j (phaseRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) p z.1.1) * z.2 (.inl (.inr j),p))
noncomputable def cascadeMarkedReadout (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) (a : Fin 3) : ((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool :=
  (cascadeRoleReadout N U mark ε hε base r z (progressionCountingRole a),
    z.1.2 (progressionCountingRole a))
include invHyp in
theorem continuous_cascadeMarkedReadout : Continuous (cascadeMarkedReadout N U mark ε hε base r) := by
  apply continuous_pi
  intro a
  refine (continuous_pi fun j => ?_).prodMk ((continuous_apply _).comp (continuous_snd.comp continuous_fst))
  have hc : Continuous (fun z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) => witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j
      (phaseRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) (progressionCountingRole a) z.1.1)) :=
    (continuous_witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j).comp
      ((continuous_pullbackPhase _ _ _ _).comp (continuous_fst.comp continuous_fst))
  exact ((continuous_apply _).comp continuous_snd).mul
    (hc.mul ((continuous_apply _).comp continuous_snd))
include invHyp in
theorem cascadeMarkedReadout_empirical (n : ℕ) :
    (cascadeJointEmpirical N U mark ε hε base r n).map
      (continuous_cascadeMarkedReadout N U mark ε hε base r).measurable.aemeasurable =
    tripleEmpiricalProbability (fun w => (modifiedCascadeWitness N U mark ε hε base n w,mark n w)) := by
  let R := cascadeMarkedReadout N U mark ε hε base r
  have hR : Measurable R := (continuous_cascadeMarkedReadout N U mark ε hε base r).measurable
  apply Subtype.ext
  change ((Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure (ternaryPhaseSupport))).map
    (cascadeJointObservation N U mark ε hε base r n)).map R = _
  rw [Measure.map_map hR (measurable_of_finite _)]
  refine Eq.trans ?_ (ternarySupportWords_push_counting (N n)
    (fun w => (modifiedCascadeWitness N U mark ε hε base n w,mark n w)))
  congr 1
  funext x a
  apply Prod.ext
  · funext j
    change cascadeRoleReadout N U mark ε hε base r
      (cascadeJointObservation N U mark ε hε base r n x) (progressionCountingRole a) j = _
    unfold cascadeRoleReadout modifiedCascadeWitness
    change cascadePolynomial N U mark ε hε base j n _ *
      (witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j (phaseRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) (progressionCountingRole a) (wordPhase (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) n x)) *
        boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n _) = _
    rw [← wordPhase_witness_factorization]
  · rfl
include invHyp in
theorem cascadeMarkedReadout_tendsto
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    Tendsto (fun n => tripleEmpiricalProbability (fun w =>
      (modifiedCascadeWitness N U mark ε hε base n w,mark n w))) (U : Filter ℕ)
        (𝓝 (ν.map (continuous_cascadeMarkedReadout N U mark ε hε base r).measurable.aemeasurable)) := by
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν
    (continuous_cascadeMarkedReadout N U mark ε hε base r)).congr'
  exact .of_forall (cascadeMarkedReadout_empirical N U mark ε hε base r)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
def lowReadComplex {α : Type*}
    (x : ((LowCascadeIndex α × Bool) × Fin 3) → ℝ) (i : LowCascadeIndex α) (a : Fin 3) : ℂ :=
  ⟨x ((i,false),a),x ((i,true),a)⟩
theorem measurable_lowReadComplex {α : Type*} (i : LowCascadeIndex α) (a : Fin 3) :
    Measurable (fun x => lowReadComplex x i a) := by
  have h : Continuous (fun x : ℝ × ℝ => Complex.mk x.1 x.2) := Complex.equivRealProdCLM.symm.continuous
  let q (x : ((LowCascadeIndex α × Bool) × Fin 3) → ℝ) : ℝ × ℝ := (x ((i,false),a),x ((i,true),a))
  have hq : Measurable q := (measurable_pi_apply ((i,false),a)).prodMk (measurable_pi_apply ((i,true),a))
  change Measurable ((fun x : ℝ × ℝ => Complex.mk x.1 x.2) ∘ q)
  exact h.measurable.comp hq
theorem lowReadComplex_read {α : Type*} (x : PhaseObservationIndex α × Fin 3 → ℂ)
    (i : LowCascadeIndex α) (a : Fin 3) :
    lowReadComplex (cascadeLowReal x) i a = x (lowCascadeSlot i,a) := by
  apply Complex.ext <;> rfl
noncomputable def cascadeLowReadout (d : (CascadeWitnessIndex U N mark ε hε base) → ℕ → ℕ)
    (z : (CascadeCompPhase N U mark ε hε base r) × (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ)) (a : Fin 3) (j : (CascadeWitnessIndex U N mark ε hε base)) : ℂ :=
  lowReadComplex z.2 (.inl j) (progressionCountingRole a) *
    (witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j (phaseRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) (progressionCountingRole a) z.1) *
      complexPathLimit (fun m => lowReadComplex z.2 (.inr (j,d j m)) (progressionCountingRole a)))
include invHyp in
theorem measurable_cascadeLowReadout (d : (CascadeWitnessIndex U N mark ε hε base) → ℕ → ℕ) :
    Measurable (cascadeLowReadout N U mark ε hε base r d) := by
  apply measurable_pi_iff.mpr
  intro a
  apply measurable_pi_iff.mpr
  intro j
  apply Measurable.mul ((measurable_lowReadComplex _ _).comp measurable_snd)
  apply Measurable.mul
  · exact ((continuous_witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j).comp
      ((continuous_pullbackPhase _ _ _ _).comp continuous_fst)).measurable
  · exact measurable_complexPathLimit.comp (measurable_pi_iff.mpr fun m =>
      (measurable_lowReadComplex _ _).comp measurable_snd)
include invHyp in
theorem cascadeLowReadout_ae (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) (d : (CascadeWitnessIndex U N mark ε hε base) → ℕ → ℕ)
    (hd : ∀ᵐ z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) ∂(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))), ∀ (j : (CascadeWitnessIndex U N mark ε hε base)) (a : Fin 3),
      complexPathLimit (fun m => z.2 (.inr (j,d j m),a)) = z.2 (.inl (.inr j),a)) :
    (cascadeLowReadout N U mark ε hε base r d ∘
      fun z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) => (z.1.1,cascadeLowReal z.2)) =ᵐ[(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))]
      (fun z a => (cascadeMarkedReadout N U mark ε hε base r z a).1) := by
  filter_upwards [hd] with z hz
  funext a j
  simp only [Function.comp_apply,cascadeLowReadout,lowReadComplex_read,lowCascadeSlot,hz]
  rfl
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
def cascadeForgetMarks : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) → (CascadeCompPhase N U mark ε hε base r) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ) :=
  fun x => (x.1.1,x.2)
include invHyp in
theorem continuous_cascadeForgetMarks : Continuous (cascadeForgetMarks N U mark ε hε base r) := by
  exact (continuous_fst.comp continuous_fst).prodMk continuous_snd
set_option maxHeartbeats 4000000 in
include invHyp in
theorem cascadeFiniteModes
    (s : Finset (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3))
    (η : ℝ) (hη : 0 < η) :
    let μ : Measure ternaryPhaseSupport := ternaryPhaseProbability
    ∃ A : FeatureModes U N μ s (SpectralIndex N), ∀ᶠ n in (U : Filter ℕ),
      (∫ x : Fin (N n) → ternaryPhaseSupport,
        dist (fun j : s => cascadeObservation N U mark ε hε base r j.val.1 n
          (fun i => (x i).val j.val.2)) (A.eval n x) ∂(Measure.pi fun _ => μ)) < η := by
  classical
  let μ : Measure ternaryPhaseSupport := ternaryPhaseProbability
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  have hA (j : (CascadeWitnessIndex U N mark ε hε base)) : (cascadePhaseArray N U mark ε hε base) j 0 = 0 := phaseWitnessArray_anchor (fun t : CascadeWitnessIndex U N mark ε hε base => (cascadeWitnessData U N mark ε hε base t).phase) j
  let f (n : ℕ) (j : s) := (cascadeObservation N U mark ε hε base r) j.val.1 n
  let index (j : s) := cascadeObservationDegree N U mark ε hε base j.val.1
  let Deg := s.attach.sup index
  have hDeg (j : s) : index j ≤ Deg := Finset.le_sup (s := s.attach) (f := index) (Finset.mem_attach _ _)
  have hB : ∀ᶠ n in (U : Filter ℕ), (∑ j : s, ∑ x,
      tensorWordMass ternaryNoiseWeight x * ‖f n j x‖^2) ≤ Fintype.card s := by
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ ∑ _j : s, (1 : ℝ) := Finset.sum_le_sum (fun j _ =>
        show CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight) ((cascadeObservation N U mark ε hε base r) j.val.1 n) ≤ 1
          from cascadeObservation_energy N U mark ε hε base r j.val.1 n)
      _ = _ := by simp
  have hBound (j : (CascadeWitnessIndex U N mark ε hε base)) := boundedPhaseFamily_eventually_energy U (cascadePhaseArray N U mark ε hε base) r j
  choose C hC hE using hBound
  let radius (i : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base)) := match i with | .inl (.inr j) => C j | _ => 0
  let total : ℝ := ∑ j : s, radius j.val.1
  have hrad (i : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base)) : 0 ≤ radius i := by
    rcases i with (j | j) | ⟨j,d⟩
    · exact le_rfl
    · exact hC j
    · exact le_rfl
  have hOne (j : s) : ∀ᶠ n in (U : Filter ℕ),
      (∀ k, Deg < ternaryWordDegree k → complexTernaryCoeff (f n j) k = 0) ∨
      ∃ (C' : Fin (N n) → Fin 3 → AddCircle (1 : ℝ)) (a : Fin 3),
        (∀ i, C' i a = 0) ∧
        (∑ i, ∑ x, ternaryNoiseWeight x * ‖C' i x‖^2) ≤ total ∧
        f n j = fun x => ∏ i, (AddCircle.toCircle (C' i (x i)) : ℂ) := by
    have hle := hDeg j
    have hsum : radius j.val.1 ≤ total := Finset.single_le_sum
      (fun (k : s) _ => hrad k.val.1) (Finset.mem_univ j)
    rcases hj : j.val.1 with (a | a) | ⟨a,d⟩
    · exact .of_forall fun n => Or.inl fun k hk => by
        simpa only [f,hj,cascadeObservation] using cascadePolynomial_high_zero N U mark ε hε base a n k
          (by have H := hle.trans_lt hk; simpa [index,hj,cascadeObservationDegree] using H)
    · filter_upwards [hE a] with n hn
      right
      refine ⟨fun i a' => boundedPhaseFamily U (cascadePhaseArray N U mark ε hε base) r a a' n i,0,?_,?_,?_⟩
      · intro i
        exact congrFun (congrFun (boundedWitnessPhase_anchor U (cascadePhaseArray N U mark ε hε base) r hA a) n) i
      · exact hn.trans (by simpa only [hj,radius] using hsum)
      · simp only [f,hj,cascadeObservation]
        rfl
    · exact .of_forall fun n => Or.inl fun k hk => by
        simpa only [f,hj,cascadeObservation] using ternaryDegreeProject_high_zero d
          (boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r a n) k
          (by have H := hle.trans_lt hk; simpa [index,hj,cascadeObservationDegree] using H)
  exact mixed_phase_and_low_features_have_modes (J := ↥s) μ U N (fun j x => x.val j.val.2)
    (fun j => ternaryPhaseProbability_uniform_role j.val.2) f Deg (Fintype.card s) total hB
      (Filter.eventually_all.mpr hOne) η hη
set_option maxHeartbeats 3000000 in
include invHyp in
theorem cascadeJointLimit_haar
    (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
      AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ)))
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    let ξ := ν.map (continuous_cascadeForgetMarks N U mark ε hε base r).measurable.aemeasurable
    (ξ : Measure ((CascadeCompPhase N U mark ε hε base r) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) = (phaseHaar (phaseResonance (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport))).prod
      ((ξ : Measure ((CascadeCompPhase N U mark ε hε base r) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map Prod.snd) := by
  classical
  let μ : Measure (ternaryPhaseSupport) := ternaryPhaseProbability
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure (ternaryPhaseSupport)))
  let q := cascadeForgetMarks N U mark ε hε base r
  let ξ := ν.map (continuous_cascadeForgetMarks N U mark ε hε base r).measurable.aemeasurable
  change ξ.val = _
  let y (n : ℕ) (x : Fin (N n) → (ternaryPhaseSupport)) (t : (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3)) := (cascadeObservation N U mark ε hε base r) t.1 n (fun i => (x i).val t.2)
  have hq : Continuous q := continuous_cascadeForgetMarks N U mark ε hε base r
  have hξ : Tendsto (countablePhaseFeatures (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) μ y) (U : Filter ℕ) (𝓝 ξ) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν hq).congr'
      (.of_forall fun n => Subtype.ext ?_)
    change ((Measure.pi fun _ : Fin (N n) => μ).map
      (cascadeJointObservation N U mark ε hε base r n)).map q = _
    rw [Measure.map_map hq.measurable (measurable_of_finite _)]
    rfl
  have hA (j : (CascadeWitnessIndex U N mark ε hε base)) : (cascadePhaseArray N U mark ε hε base) j 0 = 0 := phaseWitnessArray_anchor (fun t : CascadeWitnessIndex U N mark ε hε base => (cascadeWitnessData U N mark ε hε base t).phase) j
  obtain ⟨hL,hF,_⟩ := complementPhase_hypotheses U (cascadePhaseArray N U mark ε hε base) r hr
  let o : (ternaryPhaseSupport) := ⟨fun _ => 0,by simp [ternaryPhaseSupport,ternaryAtomSupport]⟩
  have ho (g) (j : Fin 3) : (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) g (o.val j) = 0 :=
    complementPhaseInclusion_anchor U (cascadePhaseArray N U mark ε hε base) r hA g
  exact countablePhaseFeatures_limit_independent
    (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) ternaryPhaseSupport μ U
    r.ker hL hF o ho ternaryPhaseProbability_full_support y ξ hξ (fun _ => SpectralIndex N)
    (cascadeFiniteModes N U mark ε hε base r)
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Set
namespace Green17.PhaseHaar
variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))
abbrev PhaseMargin := phaseDual (⊥ : AddSubgroup G)
abbrev PhaseJoint := phaseDual (phaseResonance F P)
abbrev ProductTerminalJoint :=
  ((PhaseJoint F P × (ℕ → ℝ)) × (ℕ → ternaryPhaseSupport))
noncomputable def productTerminalJointLaw (ν : ProbabilityMeasure (ℕ → ℝ)) :
    Measure (ProductTerminalJoint F P) :=
  ((phaseHaar (phaseResonance F P)).prod (ν : Measure (ℕ → ℝ))).prod rawJointWordLaw
instance productTerminalJointProbability (ν : ProbabilityMeasure (ℕ → ℝ)) :
    IsProbabilityMeasure (productTerminalJointLaw F P ν) :=
  inferInstanceAs (IsProbabilityMeasure (((phaseHaar (phaseResonance F P)).prod
    (ν : Measure (ℕ → ℝ))).prod rawJointWordLaw))
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))
noncomputable def phaseResidualRole (j : Fin 3) :
    ProductTerminalJoint F P → PhaseMargin (G := G) × ResidualWord false :=
  fun x => (phaseRole F P j x.1.1,fullTernaryTerminalRead j (x.1.2,x.2))
theorem measurable_phaseResidualRole (j : Fin 3) :
    Measurable (phaseResidualRole F P j) :=
  ((continuous_pullbackPhase _ _ _ _).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
    (((measurable_coordinateRelabel _).comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_rawWordRole _).comp measurable_snd))
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
set_option maxHeartbeats 1500000 in
include hitHyp invHyp termHyp in
theorem cascadeUnmarkedLaw_sameSet
    (hN : ∀ i, 0 < N i) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
      AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ)))
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν))
    (Q : Set ((CascadeWitnessIndex U N mark ε hε base) → ℂ)) (hQ : MeasurableSet Q)
    (hpos : 0 < (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | cascadeRoleReadout N U mark ε hε base r z 0 ∈ Q}) :
    0 < (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | ∀ a, (cascadeMarkedReadout N U mark ε hε base r z a).1 ∈ Q} := by
  classical
  obtain ⟨ξ,Z,hξ,hZ,hLow⟩ := cascadeLowTerminalLaw_eq N U mark ε hε base r hN hU hGrow ν hν
  obtain ⟨d,hd⟩ := exists_cascadeBoundedPhaseReadout N U mark ε hε base r ν hν
  let Y (x : JointRawResidualSpace) (j : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3)) := Z j.1 (fullTernaryTerminalRead j.2 x)
  have hY : Measurable Y := measurable_pi_iff.mpr fun j =>
    (hZ _).comp ((measurable_coordinateRelabel _).prodMap measurable_id |>.comp
      (measurable_id.prodMap (measurable_rawWordRole _)))
  let q : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) → (CascadeCompPhase N U mark ε hε base r) × (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ) := fun z => (z.1.1,cascadeLowReal z.2)
  let ρ : ProductTerminalJoint (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) → (CascadeCompPhase N U mark ε hε base r) × (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ) := fun x => (x.1.1,Y (x.1.2,x.2))
  let E := cascadeLowReadout N U mark ε hε base r d
  let η := productTerminalJointLaw (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) ξ
  let H := phaseHaar (phaseResonance (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport))
  have hq : Measurable q := (measurable_fst.comp measurable_fst).prodMk
      (continuous_cascadeLowReal.measurable.comp measurable_snd)
  have hρ : Measurable ρ := (measurable_fst.comp measurable_fst).prodMk
      (hY.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hE : Measurable E := measurable_cascadeLowReadout N U mark ε hε base r d
  have hHaar := cascadeJointLimit_haar N U mark ε hε base r hr ν hν
  let M := cascadeForgetMarks N U mark ε hε base r
  have hM := (continuous_cascadeForgetMarks N U mark ε hε base r).measurable
  letI : IsProbabilityMeasure (ν.map hM.aemeasurable).val := (ν.map hM.aemeasurable).property
  letI : IsProbabilityMeasure ((ν.map hM.aemeasurable).val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hEq : (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map q = η.map ρ := by
    let p : (CascadeCompPhase N U mark ε hε base r) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ) → (CascadeCompPhase N U mark ε hε base r) × (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ) := Prod.map id cascadeLowReal
    have hp : Measurable p := measurable_id.prodMap continuous_cascadeLowReal.measurable
    change (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map (p ∘ M) = _
    rw [← Measure.map_map hp hM]
    change ((ν.map hM.aemeasurable).val.map p) = _
    change Measure.map p (ν.map (continuous_cascadeForgetMarks N U mark ε hε base r).measurable.aemeasurable).val = _
    calc
      _ = Measure.map p (H.prod (((ν.map hM.aemeasurable).val).map Prod.snd)) :=
        congrArg (fun (m : Measure ((CascadeCompPhase N U mark ε hε base r) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) => m.map p) hHaar
      _ = _ := by
        rw [← Measure.map_prod_map _ _ measurable_id continuous_cascadeLowReal.measurable]
        rw [Measure.map_id, Measure.map_map continuous_cascadeLowReal.measurable measurable_snd]
        have ht : (((ν.map hM.aemeasurable).val).map (cascadeLowReal ∘ Prod.snd)) =
            (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map ((cascadeLowReal ∘ Prod.snd) ∘ M) :=
          Measure.map_map (continuous_cascadeLowReal.measurable.comp measurable_snd) hM
        rw [ht]
        have hComp : (cascadeLowReal ∘ Prod.snd) ∘ M = cascadeLowReal ∘ (Prod.snd : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) → (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ) := rfl
        rw [hComp, hLow]
        symm
        exact ((MeasurePreserving.id H).prod ⟨hY,rfl⟩).comp
          (measurePreserving_prodAssoc H (ξ : Measure (ℕ → ℝ)) rawJointWordLaw) |>.map_eq
  let g (z : PhaseMargin (G := ComplementPhaseGroup U (cascadePhaseArray N U mark ε hε base) r) × ResidualWord false) (j : (CascadeWitnessIndex U N mark ε hε base)) : ℂ :=
    Complex.mk (Z (.inl j,false) z.2) (Z (.inl j,true) z.2) *
      (witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j z.1 * complexPathLimit
        (fun m => Complex.mk (Z (.inr (j,d j m),false) z.2) (Z (.inr (j,d j m),true) z.2)))
  have hMk : Measurable (fun t : ℝ × ℝ => Complex.mk t.1 t.2) :=
    Complex.equivRealProdCLM.symm.continuous.measurable
  have hg : Measurable g := measurable_pi_iff.mpr fun j =>
    (hMk.comp (((hZ _).comp measurable_snd).prodMk ((hZ _).comp measurable_snd))).mul
      (((continuous_witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j).measurable.comp measurable_fst).mul
        (measurable_complexPathLimit.comp (measurable_pi_iff.mpr fun m =>
          hMk.comp (((hZ _).comp measurable_snd).prodMk ((hZ _).comp measurable_snd)))))
  have hEg (x) (a : Fin 3) :
      E (ρ x) a = g (phaseResidualRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) (progressionCountingRole a) x) := rfl
  have hAeq := cascadeLowReadout_ae N U mark ε hε base r ν d hd
  let a₀ := progressionCountingRole.symm 0
  have hPerm : progressionCountingRole a₀ = 0 := progressionCountingRole.apply_symm_apply 0
  have hEvent (s : Set (Fin 3 → (CascadeWitnessIndex U N mark ε hε base) → ℂ)) (hs : MeasurableSet s) :
      (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | (fun a => (cascadeMarkedReadout N U mark ε hε base r z a).1) ∈ s} =
      η {z | E (ρ z) ∈ s} := by
    have hset : {z | (fun a => (cascadeMarkedReadout N U mark ε hε base r z a).1) ∈ s} =ᵐ[(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))]
        ((E ∘ q) ⁻¹' s) := hAeq.symm.mono fun x hx => by
          change ((fun a => (cascadeMarkedReadout N U mark ε hε base r x a).1) ∈ s) = ((E ∘ q) x ∈ s)
          exact congrArg (fun y : Fin 3 → (CascadeWitnessIndex U N mark ε hε base) → ℂ => y ∈ s) hx
    rw [measure_congr hset,← Measure.map_apply (hE.comp hq) hs,← Measure.map_map hE hq,hEq,
      Measure.map_map hE hρ,Measure.map_apply (hE.comp hρ) hs]
    rfl
  have hp : 0 < (η.map (g ∘ phaseResidualRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) 0)) Q := by
    rw [Measure.map_apply (hg.comp (measurable_phaseResidualRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) 0)) hQ]
    have hc := hEvent ((fun z => z a₀) ⁻¹' Q) ((measurable_pi_apply a₀) hQ)
    simp only [Set.mem_preimage,hEg,hPerm] at hc
    change (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | cascadeRoleReadout N U mark ε hε base r z (progressionCountingRole a₀) ∈ Q} =
       η _ at hc
    rw [hPerm] at hc
    exact hc ▸ hpos
  have hHit : 0 < η {x | ∀ j, g (phaseResidualRole
      (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) ternaryPhaseSupport j x) ∈ Q} := by
    let F := complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r
    exact @Iff.mp _ _ (hittingLaws.exists.choose_spec ξ) (hitHyp.out hξ)
      (ComplementPhaseGroup U (cascadePhaseArray N U mark ε hε base) r) (ScalarPhaseArray N)
      inferInstance inferInstance inferInstance F
      (complementPhaseInclusion_injective U (cascadePhaseArray N U mark ε hε base) r)
      (phaseDual_compact (phaseResonance F ternaryPhaseSupport)) _ inferInstance g hg Q hQ hp
  let allS : Set (Fin 3 → (CascadeWitnessIndex U N mark ε hε base) → ℂ) := {z | ∀ a, z a ∈ Q}
  have hall : MeasurableSet allS := by
    rw [show allS = ⋂ a : Fin 3, (fun z : Fin 3 → (CascadeWitnessIndex U N mark ε hε base) → ℂ => z a) ⁻¹' Q from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun a => (measurable_pi_apply a) hQ
  have he := hEvent allS hall
  change 0 < (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | (fun a => (cascadeMarkedReadout N U mark ε hε base r z a).1) ∈ allS}
  rw [he]
  convert hHit using 2
  ext x
  simp only [allS,Set.mem_ofPred_eq,hEg]
  constructor
  · intro h a
    simpa only [Equiv.apply_symm_apply] using h (progressionCountingRole.symm a)
  · intro h a
    exact h (progressionCountingRole a)
end Green17.PhaseHaar
end
section
open scoped Topology BigOperators
namespace Green17.CharacteristicModel
open Filter Set MeasureTheory
variable {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Θ]
def labelFiltration {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    (a : ∀ k, Ω → Y k) (ha : ∀ k, Measurable (a k))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x) : Filtration ℕ mΩ where
  seq k := MeasurableSpace.comap (a k) (inferInstance : MeasurableSpace (Y k))
  le' k := (ha k).comap_le
  mono' := monotone_nat_of_le_succ fun k => by
    have he : a k = π k ∘ a (k+1) := (funext (hcoh k)).symm
    conv_lhs => rw [he]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hπ k).comap_le
theorem nested_modelCellMean_three_role_limit {Y : ℕ → Type*}
    [∀ k, Fintype (Y k)] [∀ k, MeasurableSpace (Y k)] [∀ k, MeasurableSingletonClass (Y k)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (mark : Set Ω) (hmark : MeasurableSet mark)
    (a : ∀ k, Ω → Y k) (ha : ∀ k, Measurable (a k))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x)
    (r₀ r₁ r₂ : Θ → Ω) (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (hm₀ : ν.map r₀ = μ) (hm₁ : ν.map r₁ = μ) (hm₂ : ν.map r₂ = μ) :
    let ℱ := labelFiltration a ha π hπ hcoh
    let G := μ[mark.indicator (fun _ => (1 : ℝ)) | ⨆ k, ℱ k]
    StronglyMeasurable[⨆ k, ℱ k] G ∧ (∀ᵐ x ∂μ, 0 ≤ G x ∧ G x ≤ 1) ∧
    (∫ x, G x ∂μ) = μ.real mark ∧
    Tendsto (fun k => ∫ x, modelCellMean μ (a k) mark (a k (r₀ x)) *
      modelCellMean μ (a k) mark (a k (r₁ x)) *
      modelCellMean μ (a k) mark (a k (r₂ x)) ∂ν) atTop
      (𝓝 (∫ x, G (r₀ x) * G (r₁ x) * G (r₂ x) ∂ν)) := by
  dsimp only
  let ℱ := labelFiltration a ha π hπ hcoh
  let g := mark.indicator (fun _ => (1 : ℝ))
  have hg : Integrable g μ := (integrable_const _).indicator hmark
  have h0 : ∀ᵐ x ∂μ, 0 ≤ g x := .of_forall fun x => by by_cases hx : x ∈ mark <;> simp [g,hx]
  have h1 : ∀ᵐ x ∂μ, g x ≤ 1 := .of_forall fun x => by by_cases hx : x ∈ mark <;> simp [g,hx]
  obtain ⟨hG,hInt,hLim⟩ := martingale_three_role_limit μ ν g ℱ r₀ r₁ r₂
    hr₀ hr₁ hr₂ hm₀ hm₁ hm₂ hg h0 h1
  refine ⟨stronglyMeasurable_condExp,hG,hInt.trans ?_,?_⟩
  · simp [g,integral_indicator_const _ hmark,smul_eq_mul]
  · apply hLim.congr
    intro k
    apply integral_congr_ae
    have H := modelCellMean_ae_eq_condExp μ (a k) (ha k) mark hmark
    have pull {r : Θ → Ω} (hr : Measurable r) (hm : ν.map r = μ) :
        ∀ᵐ x ∂ν, modelCellMean μ (a k) mark (a k (r x)) = μ[g | ℱ k] (r x) := by
      have hm' : ∀ᵐ y ∂ν.map r, modelCellMean μ (a k) mark (a k y) = μ[g | ℱ k] y := by
        rw [hm]
        exact H
      exact ae_of_ae_map hr.aemeasurable hm'
    filter_upwards [pull hr₀ hm₀,pull hr₁ hm₁,pull hr₂ hm₂] with x hA hB hC
    rw [← hA,← hB,← hC]
end Green17.CharacteristicModel
end
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Green17.PrefixHitting
theorem tripleIntegral_pos_of_sameSet {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : Fin 3 → Ω → A) (hY : ∀ j, Measurable (Y j))
    (hHit : ∀ Q : Set A, MeasurableSet Q → 0 < μ Q →
      0 < ν {ω | ∀ j, Y j ω ∈ Q})
    (f : A → ℝ) (hf : Measurable f) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < ∫ x, f x ∂μ) :
    0 < ∫ x, f (Y 0 x) * f (Y 1 x) * f (Y 2 x) ∂ν := by
  have hbound (x : A) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (h01 x).1]
    exact (h01 x).2
  have hi : Integrable f μ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall hbound)
  let D : Set A := {x | 0 < f x}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hf
  have hSupp : Function.support f = D := by
    ext x
    exact ⟨fun h => lt_of_le_of_ne (h01 x).1 (Ne.symm h), fun h => ne_of_gt h⟩
  have hpD : 0 < μ D := by
    rw [← hSupp]
    exact (integral_pos_iff_support_of_nonneg (fun x => (h01 x).1) hi).mp hp
  let P (ω : Ω) := f (Y 0 ω) * f (Y 1 ω) * f (Y 2 ω)
  have hP : Measurable P := ((hf.comp (hY 0)).mul (hf.comp (hY 1))).mul (hf.comp (hY 2))
  have hP0 (ω : Ω) : 0 ≤ P ω :=
    mul_nonneg (mul_nonneg (h01 _).1 (h01 _).1) (h01 _).1
  have hP1 (ω : Ω) : ‖P ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hP0 ω)]
    exact (mul_le_mul (mul_le_mul (h01 _).2 (h01 _).2 (h01 _).1 zero_le_one)
      (h01 _).2 (h01 _).1 (by positivity)).trans_eq (by norm_num)
  have hPi : Integrable P ν :=
    (integrable_const (1:ℝ)).mono' hP.aestronglyMeasurable (.of_forall hP1)
  apply (integral_pos_iff_support_of_nonneg hP0 hPi).2
  apply (hHit D hD hpD).trans_le (measure_mono ?_)
  intro x hx
  exact (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)).ne'
end Green17.PrefixHitting
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Green17.CharacteristicModel
open Green17.PrefixHitting
theorem marked_characteristic_count_pos {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, MeasurableSingletonClass (Y n)]
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 3 → X × Bool)) [IsProbabilityMeasure ν]
    (hRole : ∀ j, ν.map (fun z => z j) = μ)
    (a : ∀ n, X → Y n) (ha : ∀ n, Measurable (a n))
    (π : ∀ n, Y (n+1) → Y n) (hπ : ∀ n, Measurable (π n))
    (hcoh : ∀ n x, π n (a (n+1) x) = a n x)
    (hHit : ∀ Q : Set X, MeasurableSet Q → 0 < (μ.map Prod.fst) Q →
      0 < ν {z | ∀ j, (z j).1 ∈ Q})
    (hpos : 0 < μ.real (Prod.snd ⁻¹' ({true} : Set Bool))) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun n => ∫ z,
        modelCellMean μ (a n ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a n (z 0).1) *
        modelCellMean μ (a n ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a n (z 1).1) *
        modelCellMean μ (a n ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a n (z 2).1) ∂ν)
      atTop (𝓝 L) := by
  let mark : Set (X × Bool) := Prod.snd ⁻¹' ({true} : Set Bool)
  have hmark : MeasurableSet mark := measurable_snd (measurableSet_singleton _)
  let b := fun n => a n ∘ (Prod.fst : X × Bool → X)
  have hb (n : ℕ) : Measurable (b n) := (ha n).comp measurable_fst
  let F := labelFiltration b hb π hπ (fun n x => hcoh n x.1)
  let g := μ[mark.indicator (fun _ => (1:ℝ)) | ⨆ n, F n]
  obtain ⟨hgm,hg01,hgint,hlim⟩ := nested_modelCellMean_three_role_limit μ ν mark hmark
    b hb π hπ (fun n x => hcoh n x.1) (fun z => z 0) (fun z => z 1) (fun z => z 2)
    (measurable_pi_apply 0) (measurable_pi_apply 1) (measurable_pi_apply 2) (hRole 0) (hRole 1) (hRole 2)
  have hle : (⨆ n, F n) ≤ MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance := by
    apply iSup_le
    intro n
    change MeasurableSpace.comap (b n) inferInstance ≤ _
    unfold b
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (ha n).comap_le
  have hgm' : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance] g :=
    StronglyMeasurable.mono hgm hle
  obtain ⟨f,hf,hfEq⟩ := hgm'.exists_eq_measurable_comp
  let c (x : X) := max 0 (min 1 (f x))
  have hc : Measurable c := measurable_const.max (measurable_const.min hf.measurable)
  have hc01 (x : X) : c x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have he : (c ∘ Prod.fst : X × Bool → ℝ) =ᵐ[μ] g := by
    filter_upwards [hg01] with z hz
    change c z.1 = g z
    have hge : g z = f z.1 := congrFun hfEq z
    change 0 ≤ g z ∧ g z ≤ 1 at hz
    change max 0 (min 1 (f z.1)) = g z
    rw [← hge,min_eq_right hz.2,max_eq_right hz.1]
  have : IsProbabilityMeasure (μ.map (Prod.fst : X × Bool → X)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hμc : 0 < ∫ x, c x ∂μ.map Prod.fst := by
    rw [integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    exact (integral_congr_ae he).trans hgint ▸ hpos
  have hνc := tripleIntegral_pos_of_sameSet (μ.map Prod.fst) ν
    (fun j x => (x j).1) (fun j => measurable_fst.comp (measurable_pi_apply j)) hHit c hc hc01 hμc
  have hpull (j : Fin 3) : ∀ᵐ z ∂ν, c (z j).1 = g (z j) := by
    have H : ∀ᵐ z ∂ν.map (fun x => x j), c z.1 = g z := by
      rw [hRole j]
      exact he
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable H
  have hInt : (∫ z, c (z 0).1 * c (z 1).1 * c (z 2).1 ∂ν) =
      ∫ z, g (z 0) * g (z 1) * g (z 2) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hpull 0,hpull 1,hpull 2] with z h0 h1 h2
    rw [h0,h1,h2]
  exact ⟨_,hInt ▸ hνc,hlim⟩
end Green17.CharacteristicModel
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Green17.CharacteristicModel
open Green17.CharacteristicRefinement
include invHyp in
theorem characteristicCascade_ne_zero_of_marked_terminal {I : Type}
    (U : Ultrafilter I) (n : I → ℕ) (mark : ∀ i, TWord (n i) → Bool)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hzero : Tendsto ε atTop (𝓝 0))
    (base : CharacteristicLevel n) (c : ℂ)
    (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (n i) => if mark i x then 1 else 0))
      (U : Filter I) (𝓝 c))
    {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ k, Fintype (Y k)] [∀ k, MeasurableSpace (Y k)]
    [∀ k, MeasurableSingletonClass (Y k)]
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 3 → X × Bool)) [IsProbabilityMeasure ν]
    (hRole : ∀ j, ν.map (fun z => z j) = μ)
    (a : ∀ k, X → Y k) (ha : ∀ k, Measurable (a k))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x)
    (hHit : ∀ Q : Set X, MeasurableSet Q → 0 < (μ.map Prod.fst) Q →
      0 < ν {z | ∀ j, (z j).1 ∈ Q})
    (hpos : 0 < μ.real (Prod.snd ⁻¹' ({true} : Set Bool)))
    (hTables : ∀ k, Tendsto (fun i => selfTernaryCorr
        (levelApproximation mark (characteristicCascade U n mark ε hε base (k+1)) i))
        (U : Filter I) (𝓝 (Complex.ofReal (∫ z,
          modelCellMean μ (a k ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a k (z 0).1) *
          modelCellMean μ (a k ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a k (z 1).1) *
          modelCellMean μ (a k ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a k (z 2).1) ∂ν)))) :
    0 < c.re := by
  obtain ⟨L,hL,hlim⟩ := marked_characteristic_count_pos μ ν hRole a ha π hπ hcoh hHit hpos
  have hm := characteristicCascade_counting_limit U n mark ε hε base c _ hzero hc hTables
  have hlim' := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
  have he : c = Complex.ofReal L := tendsto_nhds_unique hm hlim'
  rw [he,Complex.ofReal_re]
  exact hL
end Green17.CharacteristicModel
end
section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement CharacteristicModel
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
abbrev MarkedCascadeLimit (α : Type*) := Fin 3 → ((α → ℂ) × Bool)
noncomputable def cascadeLimitMarginal
    (ξ : ProbabilityMeasure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base))) :
    ProbabilityMeasure (((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool) := ξ.map (f := fun z => z 0) (measurable_pi_apply 0).aemeasurable
include invHyp in
theorem cascadeLimit_role_eq (ξ : ProbabilityMeasure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base)))
    (hξ : Tendsto (fun n => tripleEmpiricalProbability (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)))
      (U : Filter ℕ) (𝓝 ξ)) (a : Fin 3) :
    ξ.map (f := fun z => z a) (measurable_pi_apply a).aemeasurable = cascadeLimitMarginal N U mark ε hε base ξ := by
  have H (j : Fin 3) := (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ
      (continuous_apply j)).congr'
    (.of_forall fun n => tripleEmpiricalProbability_role (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)) j)
  exact tendsto_nhds_unique (H a) (H 0)
include invHyp in
theorem cascadeLimit_marginal_tendsto (ξ : ProbabilityMeasure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base)))
    (hξ : Tendsto (fun n => tripleEmpiricalProbability (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)))
      (U : Filter ℕ) (𝓝 ξ)) :
    Tendsto (fun n => empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (N n)).1 (ternaryWordMass_mem (N n)).2 (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)))
      (U : Filter ℕ) (𝓝 (cascadeLimitMarginal N U mark ε hε base ξ)) :=
  (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ (continuous_apply 0)).congr'
    (.of_forall fun n => tripleEmpiricalProbability_role (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)) 0)
set_option maxHeartbeats 900000 in
include invHyp in
theorem cascadePositive_of_unmarked_hitting
    (b : base.Cells) (hb : ∀ n w, base.label n w = b)
    (hzero : Tendsto ε atTop (𝓝 0))
    (ξ : ProbabilityMeasure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base)))
    (hξ : Tendsto (fun n => tripleEmpiricalProbability (fun w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)))
      (U : Filter ℕ) (𝓝 ξ))
    (c : ℂ) (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (N i) => if mark i x then 1 else 0))
      (U : Filter ℕ) (𝓝 c))
    (hHit : ∀ Q : Set ((CascadeWitnessIndex U N mark ε hε base) → ℂ), MeasurableSet Q →
      0 < ((cascadeLimitMarginal N U mark ε hε base ξ : Measure (((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool)).map Prod.fst) Q →
      0 < (ξ : Measure (MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base))) {z : MarkedCascadeLimit (CascadeWitnessIndex U N mark ε hε base) | ∀ j, (z j).1 ∈ Q})
    (hpos : 0 < (cascadeLimitMarginal N U mark ε hε base ξ : Measure (((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool)).real (Prod.snd ⁻¹' ({true} : Set Bool))) :
    0 < c.re := by
  classical
  let Ω := ((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool
  let μ := cascadeLimitMarginal N U mark ε hε base ξ
  let Y (k : ℕ) := ((characteristicCascade U N mark ε hε base) (k+1)).Cells
  letI (k : ℕ) : Fintype (Y k) := inferInstanceAs (Fintype (((characteristicCascade U N mark ε hε base) (k+1)).Cells))
  letI (k : ℕ) : MeasurableSpace (Y k) := ⊤
  letI (k : ℕ) : MeasurableSingletonClass (Y k) := ⟨fun _ => trivial⟩
  let a (k : ℕ) (v : (CascadeWitnessIndex U N mark ε hε base) → ℂ) : Y k := cascadeEvaluate U N mark ε hε base b v (k+1)
  let p (k : ℕ) : Y (k+1) → Y k := characteristicCascadeProject U N mark ε hε base (k+1)
  have hReg (k : ℕ) (y : Y k) := cascadeEvaluate_cell_regular_of_joint U N mark ε hε base μ
    (fun _ : Ω => b) (fun j z => z.1 j)
    (fun b' => by by_cases e : b = b' <;> simp [e])
    (fun j => (continuous_apply j).comp continuous_fst)
    (fun n w => ((modifiedCascadeWitness N U mark ε hε base) n w,mark n w)) (cascadeLimit_marginal_tendsto N U mark ε hε base ξ hξ)
    (fun j => (modifiedCascadeWitness_eventually N U mark ε hε base j).mono (fun _ h => funext h)) (k+1) y
  have ha (k : ℕ) : Measurable (a k) := by
    intro s hs
    let e : ((CascadeWitnessIndex U N mark ε hε base) → ℂ) → Ω := fun v => (v,false)
    have he : Measurable e := measurable_id.prodMk measurable_const
    have H (y : Y k) : MeasurableSet {v | a k v = y} := he (hReg k y).1
    have hE : a k ⁻¹' s = ⋃ y : s, {v | a k v = y.val} := by
      ext v
      simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨a k v,h⟩,rfl⟩,fun ⟨y,h⟩ => h.symm ▸ y.property⟩
    rw [hE]
    exact MeasurableSet.iUnion fun y => H y.val
  have hRole (a : Fin 3) : (ξ : Measure (Fin 3 → Ω)).map (fun z => z a) = (μ : Measure Ω) :=
    congrArg ProbabilityMeasure.toMeasure (cascadeLimit_role_eq N U mark ε hε base ξ hξ a)
  refine characteristicCascade_ne_zero_of_marked_terminal U N mark ε hε hzero base c hc
    (μ : Measure Ω) (ξ : Measure (Fin 3 → Ω)) hRole a ha p
    (fun _ => measurable_of_finite _) (fun k v => cascadeEvaluate_coherent U N mark ε hε base b v (k+1))
    hHit hpos ?_
  intro k
  exact levelApproximation_of_joint_marked mark ((characteristicCascade U N mark ε hε base) (k+1)) (modifiedCascadeWitness N U mark ε hε base) (a k) (ha k)
    ((modifiedCascadeLabel_eventually N U mark ε hε base (k+1)).mono (fun n h w => by
      simpa only [hb] using h w)) μ ξ hξ
    (cascadeLimit_role_eq N U mark ε hε base ξ hξ) (fun y => (hReg k y).2)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement CharacteristicModel
def trivialCharacteristicLevel {N : ℕ → ℕ} : CharacteristicLevel N where
  Cells := Unit
  finiteCells := inferInstance
  label := fun _ _ => ()
set_option maxHeartbeats 1700000 in
include hitHyp invHyp termHyp in
theorem ternaryUltrafilter_positive
    (N : ℕ → ℕ) (U : Ultrafilter ℕ)
    (hN : ∀ i, 0 < N i) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (mark : ∀ i, TWord (N i) → Bool) (α : ℝ) (hα : 0 < α)
    (hDense : ∀ᶠ i in (U : Filter ℕ),
      α ≤ ∑ x : TWord (N i), if mark i x then tensorWordMass ternaryNoiseWeight x else 0)
    (c : ℂ) (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (N i) => if mark i x then 1 else 0))
      (U : Filter ℕ) (𝓝 c)) :
    0 < c.re := by
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  have h0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b : CharacteristicLevel N := trivialCharacteristicLevel
  let J := CascadeWitnessIndex U N mark e he b
  let A := cascadePhaseArray N U mark e he b
  obtain ⟨r,hr⟩ := exists_boundedPhase_retraction N (U : Filter ℕ)
  obtain ⟨ν,hν⟩ := exists_cascadeJointLimit N U mark e he b r
  let R := cascadeMarkedReadout N U mark e he b r
  let ξ := ν.map (continuous_cascadeMarkedReadout N U mark e he b r).measurable.aemeasurable
  let μ := cascadeLimitMarginal N U mark e he b ξ
  let W := modifiedCascadeWitness N U mark e he b
  have hR : Continuous R := continuous_cascadeMarkedReadout N U mark e he b r
  have hξ := cascadeMarkedReadout_tendsto N U mark e he b r ν hν
  have hMarg := cascadeLimit_marginal_tendsto N U mark e he b ξ hξ
  refine cascadePositive_of_unmarked_hitting N U mark e he b () (fun _ _ => rfl) h0 ξ hξ c hc ?_ ?_
  · intro Q hQ hp
    let j₀ := progressionCountingRole.symm 0
    have hσ : progressionCountingRole j₀ = 0 := progressionCountingRole.apply_symm_apply 0
    have hRole := congrArg ProbabilityMeasure.toMeasure (cascadeLimit_role_eq N U mark e he b ξ hξ j₀)
    have hm : (ξ : Measure (MarkedCascadeLimit J)).map (fun z => z j₀) = (μ : Measure ((J → ℂ) × Bool)) := hRole
    have hp' : 0 < (ν : Measure _) {z | cascadeRoleReadout N U mark e he b r z 0 ∈ Q} := by
      change 0 < ((μ : Measure ((J → ℂ) × Bool)).map Prod.fst) Q at hp
      rw [← hm, Measure.map_map measurable_fst (measurable_pi_apply j₀),
        Measure.map_apply (measurable_fst.comp (measurable_pi_apply j₀)) hQ] at hp
      change 0 < ((ν : Measure _).map R) _ at hp
      rw [Measure.map_apply hR.measurable ((measurable_fst.comp (measurable_pi_apply j₀)) hQ)] at hp
      change 0 < (ν : Measure _) {z | cascadeRoleReadout N U mark e he b r z (progressionCountingRole j₀) ∈ Q} at hp
      rwa [hσ] at hp
    have hHit := cascadeUnmarkedLaw_sameSet N U mark e he b r hN hU hGrow hr ν hν Q hQ hp'
    let B : Set (MarkedCascadeLimit J) := {z | ∀ j, (z j).1 ∈ Q}
    have hB : MeasurableSet B := by
      rw [show B = ⋂ j : Fin 3, (fun z : MarkedCascadeLimit J => (z j).1) ⁻¹' Q from Set.ofPred_forall _]
      exact MeasurableSet.iInter fun j => (measurable_fst.comp (measurable_pi_apply j)) hQ
    change 0 < ((ν : Measure _).map R) B
    rw [Measure.map_apply hR.measurable hB]
    exact hHit
  · let G : Set ((J → ℂ) × Bool) := Prod.snd ⁻¹' {true}
    have hG : IsClopen G := (isClopen_discrete ({true} : Set Bool)).preimage continuous_snd
    have hLim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hMarg (show (μ : Measure _ ) (frontier G) = 0 by simp [hG.frontier_eq])
    have hReal := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ((J → ℂ) × Bool)) G)).comp hLim
    change 0 < ((μ : Measure ((J → ℂ) × Bool)) G).toReal
    apply hα.trans_le
    refine ge_of_tendsto hReal ?_
    filter_upwards [hDense] with i hi
    change α ≤ ((empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (N i)).1 (ternaryWordMass_mem (N i)).2
      (fun w => (W i w,mark i w)) : Measure ((J → ℂ) × Bool)) G).toReal
    rw [empiricalProbability_toReal _ _ _ _ hG.1.measurableSet]
    refine hi.trans_eq ?_
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : mark i x = true <;> simp [G,hx]
end Green17.PhaseHaar
end
section
open Filter
namespace Green17
def IsRestrictedAPWithDiagonal {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (x d : Fin n → ZMod 3) : Prop :=
  (∀ i, d i = 0 ∨ d i = 1) ∧ x ∈ A ∧ x + d ∈ A ∧ x + 2 • d ∈ A
noncomputable def numRestrictedAPsWithDiagonal {n : ℕ} (A : Finset (Fin n → ZMod 3)) : ℕ :=
  Nat.card {p : (Fin n → ZMod 3) × (Fin n → ZMod 3) //
    IsRestrictedAPWithDiagonal A p.1 p.2}
theorem numRestrictedAPsWithDiagonal_eq {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    numRestrictedAPsWithDiagonal A = numRestrictedAPs A + A.card := by
  classical
  let P : (Fin n → ZMod 3) × (Fin n → ZMod 3) → Prop :=
    fun p => IsRestrictedAPWithDiagonal A p.1 p.2
  let U := (Finset.univ.filter P)
  have hfull : numRestrictedAPsWithDiagonal A = U.card := by
    rw [numRestrictedAPsWithDiagonal, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype P
  have hnon : numRestrictedAPs A = (U.filter fun p => p.2 ≠ 0).card := by
    rw [numRestrictedAPs, Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype (fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) =>
      IsRestrictedAP A p.1 p.2)]
    congr 1
    ext p
    simp [U, P, IsRestrictedAP, IsRestrictedAPWithDiagonal, and_left_comm, and_comm,
      and_assoc]
  let e : (Fin n → ZMod 3) ↪ (Fin n → ZMod 3) × (Fin n → ZMod 3) :=
    ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩
  have hdiag : (U.filter fun p => ¬ p.2 ≠ 0) = A.map e := by
    ext p
    obtain ⟨x, d⟩ := p
    rw [Finset.mem_map]
    by_cases h : d = 0
    · subst d
      have hmem : (x, (0 : 𝔽₃ n)) ∈ U.filter (fun p => ¬p.2 ≠ 0) ↔ x ∈ A := by
        simp [U, P, IsRestrictedAPWithDiagonal]
      rw [hmem]
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨a, ha, he⟩
        have haeq : a = x := congrArg Prod.fst he
        exact haeq ▸ ha
    · constructor
      · intro hp
        exact False.elim ((Finset.mem_filter.mp hp).2 h)
      · rintro ⟨a, _, he⟩
        exact False.elim (h (congrArg Prod.snd he).symm)
  rw [hfull, hnon, ← Finset.card_map e, ← hdiag]
  exact (U.card_filter_add_card_filter_not (fun p => p.2 ≠ 0)).symm
def binaryStep (n : ℕ) (b : Fin n → Bool) : Fin n → ZMod 3 :=
  fun i => if b i then 1 else 0
def binaryStepEquiv (n : ℕ) :
    (Fin n → Bool) ≃ {d : 𝔽₃ n // ∀ i, d i = 0 ∨ d i = 1} where
  toFun b := ⟨binaryStep n b, fun i => by cases h : b i <;> simp [binaryStep, h]⟩
  invFun d i := decide (d.1 i = 1)
  left_inv b := by
    funext i
    cases h : b i <;> simp [binaryStep, h]
  right_inv d := by
    apply Subtype.ext
    funext i
    rcases d.2 i with h | h <;> simp [binaryStep, h]
theorem numRestrictedAPsWithDiagonal_eq_card_binary {n : ℕ} (A : Finset (𝔽₃ n)) :
    numRestrictedAPsWithDiagonal A =
      Nat.card {p : 𝔽₃ n × (Fin n → Bool) //
        p.1 ∈ A ∧ p.1 + binaryStep n p.2 ∈ A ∧ p.1 + 2 • binaryStep n p.2 ∈ A} := by
  classical
  unfold numRestrictedAPsWithDiagonal
  apply Nat.card_congr
  refine {
    toFun := fun p => ⟨(p.1.1, (binaryStepEquiv n).symm ⟨p.1.2, p.2.1⟩), ?_⟩
    invFun := fun p => ⟨(p.1.1, binaryStep n p.1.2), ⟨((binaryStepEquiv n) p.1.2).2, p.2⟩⟩
    left_inv := ?_
    right_inv := ?_ }
  · have he : binaryStep n ((binaryStepEquiv n).symm ⟨p.1.2, p.2.1⟩) = p.1.2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (binaryStepEquiv n) ⟨p.1.2, p.2.1⟩)
    simpa only [he] using p.2.2
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl
      (congrArg Subtype.val (Equiv.apply_symm_apply (binaryStepEquiv n) ⟨p.1.2, p.2.1⟩))
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl (Equiv.symm_apply_apply (binaryStepEquiv n) p.1.2)
def DiagonalIncludedSupersaturation : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (Fin n → ZMod 3),
      α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPsWithDiagonal A : ℝ)
end Green17
end
section
open Filter
namespace Green17
theorem bad_sequence_of_not_diagonalIncluded (h : ¬ DiagonalIncludedSupersaturation) :
    ∃ α : ℝ, 0 < α ∧
      ∃ N : ℕ → ℕ, (∀ m, m ≤ N m) ∧
        ∃ A : ∀ m, Finset (𝔽₃ (N m)), ∀ m,
          α * (3 : ℝ) ^ N m ≤ ((A m).card : ℝ) ∧
            (numRestrictedAPsWithDiagonal (A m) : ℝ) <
              (1 / ((m : ℝ) + 1)) * (6 : ℝ) ^ N m := by
  classical
  have hα : ∃ α : ℝ, 0 < α ∧ ¬ (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset (𝔽₃ n), α * 3 ^ n ≤ (A.card : ℝ) →
        c * 6 ^ n ≤ (numRestrictedAPsWithDiagonal A : ℝ)) := by
    by_contra hn
    apply h
    intro α ha
    by_contra hc
    exact hn ⟨α, ha, hc⟩
  obtain ⟨α, ha, hnone⟩ := hα
  have hstep : ∀ m : ℕ, ∃ n : ℕ, ∃ A : Finset (𝔽₃ n), m ≤ n ∧
      α * (3 : ℝ) ^ n ≤ (A.card : ℝ) ∧
      (numRestrictedAPsWithDiagonal A : ℝ) < (1 / ((m : ℝ) + 1)) * (6 : ℝ) ^ n := by
    intro m
    by_contra hm
    apply hnone
    refine ⟨1 / ((m : ℝ) + 1), by positivity, eventually_atTop.2 ⟨m, ?_⟩⟩
    intro n hmn A hA
    by_contra hbad
    exact hm ⟨n, A, hmn, hA, lt_of_not_ge hbad⟩
  choose N A hN hA hbound using hstep
  exact ⟨α, ha, N, hN, A, fun m => ⟨hA m, hbound m⟩⟩
end Green17
end
section
open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal
namespace Green17
open PhaseHaar CharacteristicRefinement
noncomputable def markF3 {n : ℕ} (A : Finset (𝔽₃ n)) (w : TWord n) : Bool := by
  classical
  exact decide (w ∈ A)
theorem markF3_density {n : ℕ} (A : Finset (𝔽₃ n)) :
    (∑ x : TWord n, if markF3 A x then tensorWordMass ternaryNoiseWeight x else 0) =
      (A.card : ℝ)/(3 : ℝ)^n := by
  classical
  have hw (x : TWord n) : tensorWordMass ternaryNoiseWeight x = (1/3 : ℝ)^n := by
    simp [tensorWordMass,ternaryNoiseWeight]
  let B : Finset (TWord n) := A
  have hB : Finset.univ.filter (fun x : TWord n => markF3 A x = true) = B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, markF3, decide_eq_true_eq] <;> rfl
  simp_rw [hw]
  rw [← Finset.sum_filter, hB, Finset.sum_const, nsmul_eq_mul]
  change (A.card : ℝ) * (1 / 3 : ℝ)^n = _
  simp [div_eq_mul_inv]
theorem selfTernaryCorr_markCells {n : ℕ} (m : TWord n → Bool) :
    selfTernaryCorr (fun x => if m x then 1 else 0) =
      (jointTernaryCells m (fun _ => true) : ℂ) := by
  unfold selfTernaryCorr tensorCorr jointTernaryCells
  simp only [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro l _
  have hf : roleWord (m l) (m x) (m y) = (fun _ => true) ↔ m l = true ∧ m x = true ∧ m y = true := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨hl,hx,hy⟩
      funext j
      fin_cases j <;> assumption
  simp only [hf]
  cases hl : m l <;> cases hx : m x <;> cases hy : m y <;> simp [hf,hl,hx,hy]
def supportBinaryWords (n : ℕ) :
    (Fin n → ternaryPhaseSupport) ≃ 𝔽₃ n × (Fin n → Bool) where
  toFun x := (fun i => (ternaryPhaseSupportEquiv.symm (x i)).1,
    fun i => (ternaryPhaseSupportEquiv.symm (x i)).2)
  invFun x i := ternaryPhaseSupportEquiv (x.1 i,x.2 i)
  left_inv x := by funext i; exact ternaryPhaseSupportEquiv.apply_symm_apply _
  right_inv x := by
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (ternaryPhaseSupportEquiv.symm_apply_apply (x.1 i,x.2 i))
    · exact congrArg Prod.snd (ternaryPhaseSupportEquiv.symm_apply_apply (x.1 i,x.2 i))
theorem supportBinaryWords_roles {n : ℕ} (x : Fin n → ternaryPhaseSupport) :
    let p := supportBinaryWords n x
    (fun i => (x i).val 0) = p.1 ∧
    (fun i => (x i).val 1) = p.1 + binaryStep n p.2 ∧
    (fun i => (x i).val 2) = p.1 + 2 • binaryStep n p.2 := by
  let p := supportBinaryWords n x
  have h (i : Fin n) (r : Fin 3) :
      (x i).val r = ternaryRole r (p.1 i,p.2 i) :=
    (congrArg (fun t : ternaryPhaseSupport => t.val r)
      (ternaryPhaseSupportEquiv.apply_symm_apply (x i))).symm
  refine ⟨funext (fun i => ?_),funext (fun i => ?_),funext (fun i => ?_)⟩
  · change (x i).val 0 = p.1 i
    rw [h i 0]
    change ternaryRole 0 (p.1 i,p.2 i) = (p.1 i : Fin 3)
    cases hb : p.2 i
    · change (p.1 i : Fin 3) + 0 = p.1 i
      exact add_zero _
    · change (p.1 i : Fin 3) + 0 = p.1 i
      exact add_zero _
  · rw [h i 1]
    change ternaryRole 1 (p.1 i,p.2 i) = p.1 i + binaryStep n p.2 i
    cases hb : p.2 i
    · change (p.1 i : Fin 3) + 0 = p.1 i + binaryStep n p.2 i
      simp only [binaryStep,hb] <;> rfl
    · simp [ternaryRole,binaryStep,hb] <;> rfl
  · rw [h i 2]
    change ternaryRole 2 (p.1 i,p.2 i) = p.1 i + 2 • binaryStep n p.2 i
    cases hb : p.2 i <;> simp [ternaryRole,binaryStep,hb,two_nsmul] <;> rfl
theorem supportBinaryWords_mark_iff {n : ℕ} (A : Finset (𝔽₃ n))
    (x : Fin n → ternaryPhaseSupport) :
    (∀ a : Fin 3, markF3 A (fun i => (x i).val (progressionCountingRole a)) = true) ↔
      let p := supportBinaryWords n x
      p.1 ∈ A ∧ p.1 + binaryStep n p.2 ∈ A ∧ p.1 + 2 • binaryStep n p.2 ∈ A := by
  let p := supportBinaryWords n x
  have e : (∀ a : Fin 3, markF3 A (fun i => (x i).val (progressionCountingRole a)) = true) ↔
      ∀ a : Fin 3, markF3 A (fun i => (x i).val a) = true := by
    constructor
    · intro h j
      simpa only [Equiv.apply_symm_apply] using h (progressionCountingRole.symm j)
    · intro h j
      exact h _
  rw [e]
  rcases supportBinaryWords_roles x with ⟨h0,h1,h2⟩
  have L (w : 𝔽₃ n) : markF3 A w = true ↔ w ∈ A := by simp [markF3] <;> rfl
  constructor
  · intro h
    exact ⟨(L _).mp ((congrArg (markF3 A) h0) ▸ h 0),
      (L _).mp ((congrArg (markF3 A) h1) ▸ h 1),
      (L _).mp ((congrArg (markF3 A) h2) ▸ h 2)⟩
  · rintro ⟨ha,hb,hc⟩ j
    fin_cases j
    · exact (congrArg (markF3 A) h0).trans ((L _).mpr ha)
    · exact (congrArg (markF3 A) h1).trans ((L _).mpr hb)
    · exact (congrArg (markF3 A) h2).trans ((L _).mpr hc)
set_option maxHeartbeats 600000 in
theorem selfTernaryCorr_markF3 {n : ℕ} (A : Finset (𝔽₃ n)) :
    selfTernaryCorr (fun x => if markF3 A x then 1 else 0) =
      Complex.ofReal ((numRestrictedAPsWithDiagonal A : ℝ)/(6 : ℝ)^n) := by
  classical
  rw [selfTernaryCorr_markCells]
  refine congrArg Complex.ofReal ?_
  let m := markF3 A
  let B : Set (Fin 3 → Bool) := {z | ∀ j, z j = true}
  have hB : MeasurableSet B := by
    rw [show B = ⋂ j : Fin 3, (fun z : Fin 3 → Bool => z j) ⁻¹' {true} from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j (measurableSet_singleton _)
  have hMass : (tripleEmpiricalProbability m : Measure (Fin 3 → Bool)).real B =
      jointTernaryCells m (fun _ => true) := tripleEmpiricalProbability_cell m id (fun _ => true) hB
  change (jointTernaryCells m (fun _ => true) : ℝ) = _
  rw [← hMass,← ternarySupportWords_push_counting n m]
  erw [← finiteWordEmpirical_apply_eq_measure_map,Measure.real,empiricalProbability_toReal _ _ _ _ hB]
  let p (a : 𝔽₃ n × (Fin n → Bool)) : Prop :=
    a.1 ∈ A ∧ a.1 + binaryStep n a.2 ∈ A ∧ a.1 + 2 • binaryStep n a.2 ∈ A
  have hW (x : Fin n → ternaryPhaseSupport) :
      coordinateProductWeight (fun (_ : Fin n) t =>
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t}) x = (1/6 : ℝ)^n := by
    unfold coordinateProductWeight
    simp_rw [ternaryPhaseProbability_atom]
    simp
  have hs (x : Fin n → ternaryPhaseSupport) :
      (fun a => m (fun i => (x i).val (progressionCountingRole a))) ∈ B ↔ p (supportBinaryWords n x) :=
    supportBinaryWords_mark_iff A x
  simp only [hW,hs]
  rw [show (∑ x : Fin n → ternaryPhaseSupport, if p (supportBinaryWords n x) then (1/6 : ℝ)^n else 0) =
    ∑ a : 𝔽₃ n × (Fin n → Bool), if p a then (1/6 : ℝ)^n else 0 from
      Fintype.sum_equiv (supportBinaryWords n) _ _ (fun _ => rfl)]
  rw [numRestrictedAPsWithDiagonal_eq_card_binary, Nat.card_eq_fintype_card]
  change (∑ a, if p a then (1/6 : ℝ)^n else 0) = (Fintype.card {a // p a} : ℝ)/(6 : ℝ)^n
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype]
  simp only [div_eq_mul_inv,one_mul,inv_pow]
end Green17
end
section
open Filter
open scoped Topology
namespace Green17
open PhaseHaar CharacteristicRefinement
include hitHyp invHyp termHyp in
theorem diagonalIncludedSupersaturation : DiagonalIncludedSupersaturation := by
  by_contra h
  obtain ⟨α,hα,N,hN,A,hBad⟩ := bad_sequence_of_not_diagonalIncluded h
  let d (i : ℕ) := N (i+1)
  let sets (i : ℕ) := A (i+1)
  let V : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hd (i : ℕ) : 0 < d i := (Nat.zero_lt_succ i).trans_le (hN (i+1))
  have hg : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with i hi
    exact hi.trans ((Nat.le_succ i).trans (hN (i+1)))
  let mark (i : ℕ) := markF3 (sets i)
  have hDense : ∀ᶠ i in (V : Filter ℕ), α ≤
      ∑ x : TWord (d i), if mark i x then tensorWordMass ternaryNoiseWeight x else 0 := by
    apply Filter.Eventually.of_forall
    intro i
    change α ≤ ∑ x : TWord (d i), if markF3 (sets i) x then _ else 0
    rw [markF3_density]
    exact (le_div_iff₀ (by positivity : 0 < (3 : ℝ)^d i)).mpr (hBad (i+1)).1
  let f (i : ℕ) := (numRestrictedAPsWithDiagonal (sets i) : ℝ) / (6 : ℝ)^d i
  have hUpper (i : ℕ) : f i ≤ 1 / (((i+1 : ℕ) : ℝ)+1) :=
    ((div_lt_iff₀ (by positivity : 0 < (6 : ℝ)^d i)).mpr (hBad (i+1)).2).le
  have hPos (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have hSmall : Tendsto (fun i : ℕ => 1 / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)
  have hFin : Tendsto f atTop (𝓝 0) := squeeze_zero hPos hUpper hSmall
  have hCorr : Tendsto (fun i => selfTernaryCorr (fun x : TWord (d i) => if mark i x then 1 else 0))
      (V : Filter ℕ) (𝓝 0) := by
    have H := (Complex.continuous_ofReal.tendsto 0).comp (hFin.mono_left hV)
    rw [Complex.ofReal_zero] at H
    exact H.congr' (.of_forall fun i => (selfTernaryCorr_markF3 (sets i)).symm)
  have hh := ternaryUltrafilter_positive d V hd hV (hg.mono_left hV) mark α hα hDense 0 hCorr
  simpa using hh
end Green17
end
end

open Green17
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Green17_green_17_parts_ii_R3_H3_R1.H4 := by
  intro ht hh hi
  letI : Fact (∀ U, U ∈ (terminalFilters catalogueLaws.exists.choose).exists.choose) := ⟨ht⟩
  letI : Fact (catalogueLaws.exists.choose ⊆ hittingLaws.exists.choose) := ⟨hh⟩
  letI : Fact (let a := Real.sqrt (3/2)
  let b := Real.sqrt (1/2)
  let s (k x : Fin 3) := if k=0 then (1:ℝ) else if k=1 then
    (if x=0 then a else if x=1 then -a else 0) else (if x=2 then -2*b else b)
  ∀ ε : ℝ, 0<ε → ∃ D : ℕ, ∃ δ : ℝ, 0<δ ∧
  ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
  (∀ x, ‖f x‖≤1) → (∀ x, ‖g x‖≤1) → (∀ x, ‖h x‖≤1) →
  ε ≤ ‖∑ x, ∑ z, ∑ y, ((∏ i, if (y i=x i ∧ z i=x i) ∨ (y i=x i+1 ∧ z i=x i+2)
    then 1/6 else 0 : ℝ) : ℂ) * (g y * f x * h z)‖ →
  let w := (∏ _i : Fin n, 1/3 : ℝ)
  ∃ P : {p : Fin n → Fin 3 → ℂ // ∀ i x, ‖p i x‖=1}, ∃ L : (Fin n → Fin 3) → ℂ,
    (∀ i, P.val i 0=1) ∧
    (∀ k : Fin n → Fin 3, D < (Finset.univ.filter fun i => k i ≠ 0).card →
       ∑ x, (w:ℂ) * (L x * star ((∏ i, s (k i) (x i) : ℝ) : ℂ)) = 0) ∧
    (∑ x, w * ‖L x‖^2) ≤ 1 ∧
    δ ≤ ‖∑ x, (w:ℂ) * (f x * star (L x * ∏ i, P.val i (x i)))‖) := ⟨hi⟩
  intro α hα
  obtain ⟨c,hc,h⟩ := diagonalIncludedSupersaturation α hα
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro A hA
  rw [← numRestrictedAPsWithDiagonal_eq]
  exact hn A hA
