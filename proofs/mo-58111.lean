import OMAStatements.S_mo_58111
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Topology
open Filter MeasureTheory Set Real

noncomputable section
namespace OMA.S_mo_58111

abbrev Config := Configuration
variable {d n : ℕ}

lemma length_nonneg (x : Fin d → ℝ) : 0 ≤ squaredLength x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma length_sub_comm (x y : Fin d → ℝ) :
    squaredLength (x - y) = squaredLength (y - x) := by
  exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm (x i) (y i)

lemma length_add_le (x y : Fin d → ℝ) :
    squaredLength (x + y) ≤ 2 * (squaredLength x + squaredLength y) := by
  unfold squaredLength
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x a - y a)]

lemma length_sub_le (x y : Fin d → ℝ) :
    squaredLength (x - y) ≤ 2 * (squaredLength x + squaredLength y) := by
  simpa [sub_eq_add_neg, squaredLength] using length_add_le x (-y)

lemma continuous_length (d : ℕ) : Continuous (@squaredLength d) := by
  unfold squaredLength
  fun_prop

lemma continuous_weight (d n : ℕ) :
    Continuous (weight (d := d) (n := n)) := by
  unfold weight
  apply Continuous.mul
  · apply Real.continuous_exp.comp
    apply Continuous.neg
    exact continuous_finsetSum _ fun i _ ↦ (continuous_length d).comp (continuous_apply i)
  · apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro j _
    split_ifs
    · exact continuous_const
    · exact continuous_sqrt.comp
        ((continuous_length d).comp ((continuous_apply i).sub (continuous_apply j)))

lemma weight_nonneg (z : Config d n) : 0 ≤ weight z := by
  unfold weight
  apply mul_nonneg (exp_pos _).le
  exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ by
    split_ifs <;> positivity

lemma integrable_weight (d n : ℕ) : Integrable (weight (d := d) (n := n)) := by
  let m : ℕ := (n + 1) ^ 2
  let C : ℝ := 1 + 8 * m
  have hm : (0 : ℝ) < m := by dsimp [m]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have gauss : Integrable (fun z : Config d n ↦
      exp (-(∑ i, squaredLength (z i)) / 2)) := by
    have h₁ : Integrable (fun x : Fin d → ℝ ↦ ∏ a, exp (-(1 / 2 : ℝ) * (x a)^2)) := by
      exact Integrable.fintype_prod (fun _ ↦ integrable_exp_neg_mul_sq (by norm_num))
    have hprod : Integrable (fun z : Config d n ↦ ∏ i, ∏ a,
        exp (-(1 / 2 : ℝ) * (z i a)^2)) :=
      Integrable.fintype_prod (fun _ : Fin (n+1) ↦ h₁)
    have heq : (fun z : Config d n ↦ exp (-(∑ i, squaredLength (z i)) / 2)) =
        (fun z ↦ ∏ i, ∏ a, exp (-(1 / 2 : ℝ) * (z i a)^2)) := by
      funext z
      simp only [← exp_sum, ← Finset.mul_sum]
      unfold squaredLength
      congr 1
      ring
    rw [heq]
    exact hprod
  apply (gauss.const_mul (C ^ m)).mono' (continuous_weight d n).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg z)]
  let S : ℝ := ∑ i, squaredLength (z i)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ length_nonneg _
  have ht : 0 ≤ S / (2 * (m : ℝ)) := by positivity
  have hconstant : 1 + 4 * S ≤ C * exp (S / (2 * (m : ℝ))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hC)
    have he : 8 * (m : ℝ) * (S / (2 * (m : ℝ))) = 4 * S := by
      field_simp
      ring
    dsimp [C]
    nlinarith
  have hfactor (i j : Fin (n+1)) :
      (if i = j then 1 else sqrt (squaredLength (z i-z j))) ≤
        C * exp (S / (2 * (m : ℝ))) := by
    refine le_trans ?_ hconstant
    split_ifs
    · linarith
    · have hi : squaredLength (z i) ≤ S :=
        Finset.single_le_sum (fun j _ ↦ length_nonneg (z j)) (Finset.mem_univ i)
      have hj : squaredLength (z j) ≤ S :=
        Finset.single_le_sum (fun j _ ↦ length_nonneg (z j)) (Finset.mem_univ j)
      have hdist : squaredLength (z i-z j) ≤ 4*S := by
        linarith [length_sub_le (z i) (z j)]
      have hsq := Real.sq_sqrt (length_nonneg (z i-z j))
      nlinarith [sq_nonneg (sqrt (squaredLength (z i-z j)) - 1)]
  change exp (-S) * _ ≤ C ^ m * exp (-S / 2)
  have hp :
      (∏ i : Fin (n+1), ∏ j : Fin (n+1),
        if i = j then 1 else sqrt (squaredLength (z i - z j))) ≤
        ∏ _i : Fin (n+1), ∏ _j : Fin (n+1), C * exp (S / (2 * (m : ℝ))) := by
    refine Finset.prod_le_prod ?_ (fun i _ ↦ Finset.prod_le_prod ?_ (fun j _ ↦ hfactor i j))
    · exact fun i _ ↦ Finset.prod_nonneg fun j _ ↦ by split_ifs <;> positivity
    · intro j _
      split_ifs <;> positivity
  calc
    _ ≤ exp (-S) * (C * exp (S / (2 * (m : ℝ)))) ^ m := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      simpa [m, pow_mul, pow_two] using hp
    _ = C ^ m * exp (-S / 2) := by
      rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]
      congr 2
      field_simp
      ring

lemma partition_pos (hd : 3 ≤ d) : 0 < partition d n := by
  let a : Fin d := ⟨0, by omega⟩
  let z : Config d n := fun i _ ↦ i.val
  apply integral_pos_of_integrable_nonneg_nonzero (continuous_weight d n) (integrable_weight d n)
    (fun _ ↦ weight_nonneg _) (x := z)
  apply ne_of_gt
  unfold weight
  refine mul_pos (exp_pos _) (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_)
  split_ifs with h
  · norm_num
  · apply sqrt_pos.2
    have hij : ((i.val : ℕ) : ℝ) ≠ (j.val : ℕ) := by
      exact_mod_cast (Fin.val_ne_of_ne h)
    refine lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hij)) ?_
    exact Finset.single_le_sum (fun b _ ↦ sq_nonneg ((z i - z j) b)) (Finset.mem_univ a)

def shift (a b : Fin d) (w : ℂ) : Fin d → ℝ :=
  fun i ↦ if i = a then w.re else if i = b then w.im else 0

lemma continuous_shift (a b : Fin d) : Continuous (shift a b) := by
  apply continuous_pi
  intro i
  unfold shift
  split_ifs
  · exact Complex.continuous_re
  · exact Complex.continuous_im
  · exact continuous_const

lemma length_shift_add {a b : Fin d} (hab : a ≠ b)
    (v : Fin d → ℝ) (w : ℂ) :
    squaredLength (v + shift a b w) =
      Complex.normSq (w + ⟨v a, v b⟩) +
        ∑ j ∈ ((Finset.univ.erase a).erase b), v j ^ 2 := by
  classical
  let f : Fin d → ℝ := fun j ↦ (v j + shift a b w j) ^ 2
  have ha : a ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  have hb : b ∈ (Finset.univ : Finset (Fin d)).erase a := by simp [Ne.symm hab]
  change ∑ j, f j = _
  rw [← Finset.sum_erase_add _ f ha, ← Finset.sum_erase_add _ f hb]
  have hc : ∑ j ∈ ((Finset.univ.erase a).erase b), f j =
      ∑ j ∈ ((Finset.univ.erase a).erase b), v j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    simp [f, shift, hj.1, hj.2]
  rw [hc]
  simp [f, shift, Ne.symm hab, Complex.normSq_apply]
  ring

lemma length_shift {a b : Fin d} (hab : a ≠ b) (w : ℂ) :
    squaredLength (shift a b w) = ‖w‖ ^ 2 := by
  have hzero : (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 := rfl
  simpa [Complex.normSq_eq_norm_sq, hzero] using length_shift_add hab 0 w

lemma circle_integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : Continuous f) (c : ℂ) (r : ℝ) : CircleIntegrable f c r :=
  hf.continuousOn.circleIntegrable'

lemma normSq_le_circleAverage {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (r : ℝ) : Complex.normSq (g 0) ≤ circleAverage (fun w ↦ Complex.normSq (g w)) 0 r := by
  let f : ℂ → ℂ := fun w ↦ g w * star (g 0)
  have hf : Differentiable ℂ f := hg.mul (differentiable_const _)
  have hmean : circleAverage f 0 r = f 0 :=
    (hf.diffContOnCl : DiffContOnCl ℂ f (Metric.ball 0 |r|)).circleAverage
  have hreal : circleAverage (fun w ↦ (f w).re) 0 r = Complex.normSq (g 0) := by
    change circleAverage (Complex.reCLM ∘ f) 0 r = _
    rw [Complex.reCLM.circleAverage_comp_comm (circle_integrable_of_continuous hf.continuous 0 r), hmean]
    simp [f, Complex.normSq_apply, Complex.mul_re]
  have hc₁ : Continuous (fun w ↦ 2 * (f w).re) :=
    continuous_const.mul (Complex.continuous_re.comp hf.continuous)
  have hc₂ : Continuous (fun w ↦ Complex.normSq (g w)) :=
    Complex.continuous_normSq.comp hg.continuous
  have hc₃ : Continuous (fun w ↦ 2 * (f w).re - Complex.normSq (g 0)) :=
    hc₁.sub continuous_const
  have hpoint (w : ℂ) : 2 * (f w).re - Complex.normSq (g 0) ≤ Complex.normSq (g w) := by
    have h := Complex.normSq_nonneg (g w - g 0)
    rw [Complex.normSq_sub] at h
    change 0 ≤ Complex.normSq (g w) + Complex.normSq (g 0) - 2 * (f w).re at h
    linarith
  have h := circleAverage_mono (circle_integrable_of_continuous hc₃ 0 r)
    (circle_integrable_of_continuous hc₂ 0 r) (fun w _ ↦ hpoint w)
  rw [circleAverage_fun_sub (circle_integrable_of_continuous hc₁ 0 r)
    (circle_integrable_of_continuous continuous_const 0 r), circleAverage_const] at h
  change circleAverage (fun w ↦ (2 : ℝ) • (f w).re) 0 r - _ ≤ _ at h
  rw [circleAverage_fun_smul, hreal] at h
  simpa [smul_eq_mul, two_mul] using h

lemma product_le_circleAverage {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℂ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (r : ℝ) :
    (∏ j ∈ s, (Complex.normSq (u j) + c j)) ≤
      circleAverage (fun w ↦ ∏ j ∈ s, (Complex.normSq (w + u j) + c j)) 0 r := by
  let g := fun (t : Finset ι) (w : ℂ) ↦ ∏ j ∈ t, (w + u j)
  let C := fun t ↦ ∏ j ∈ s \ t, c j
  have hg (t : Finset ι) : Differentiable ℂ (g t) := by
    unfold g
    exact Differentiable.fun_finsetProd fun j _ ↦ differentiable_id.add (differentiable_const _)
  have hterm (t : Finset ι) (w : ℂ) :
      (∏ j ∈ t, Complex.normSq (w + u j)) * (∏ j ∈ s \ t, c j) =
      C t • Complex.normSq (g t w) := by
    simp only [C, g, smul_eq_mul, map_prod]
    exact mul_comm _ _
  have hexp (w : ℂ) : (∏ j ∈ s, (Complex.normSq (w + u j) + c j)) =
      ∑ t ∈ s.powerset, C t • Complex.normSq (g t w) := by
    rw [Finset.prod_add]
    exact Finset.sum_congr rfl fun t _ ↦ hterm t w
  rw [← show (∏ j ∈ s, (Complex.normSq (0 + u j) + c j)) =
    (∏ j ∈ s, (Complex.normSq (u j) + c j)) by simp]
  simp_rw [hexp]
  have hcont (t : Finset ι) : Continuous (fun w ↦ C t • Complex.normSq (g t w)) :=
    continuous_const.mul (Complex.continuous_normSq.comp (hg t).continuous)
  rw [circleAverage_fun_sum (s := s.powerset) (f := fun t w ↦ C t • Complex.normSq (g t w))
    (fun t _ ↦ circle_integrable_of_continuous (hcont t) 0 r)]
  apply Finset.sum_le_sum
  intro t _
  rw [circleAverage_fun_smul]
  exact mul_le_mul_of_nonneg_left (normSq_le_circleAverage (hg t) r)
    (Finset.prod_nonneg fun j _ ↦ hc j)

def move (v : Fin d → ℝ) : Config d n :=
  fun i ↦ if i = 0 then v else 0

lemma move_zero (z : Config d n) (v : Fin d → ℝ) :
    (z + move (n := n) v) 0 = z 0 + v := by simp [move]

lemma move_succ (z : Config d n) (v : Fin d → ℝ) (j : Fin n) :
    (z + move (n := n) v) j.succ = z j.succ := by simp [move]

lemma continuous_move : Continuous (move (d := d) (n := n)) := by
  apply continuous_pi
  intro i
  unfold move
  split_ifs
  · exact continuous_id
  · exact continuous_const

def tailWeight (z : Config d n) : ℝ :=
  exp (-(∑ i : Fin n, squaredLength (z i.succ))) *
    ∏ i : Fin n, ∏ j : Fin n,
      if i = j then 1 else sqrt (squaredLength (z i.succ - z j.succ))

lemma tailWeight_nonneg (z : Config d n) : 0 ≤ tailWeight z := by
  unfold tailWeight
  refine mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ ?_)
  split_ifs <;> positivity

lemma weight_split (z : Config d n) :
    weight z = exp (-squaredLength (z 0)) * tailWeight z *
      ∏ j : Fin n, squaredLength (z 0 - z j.succ) := by
  let f : Fin (n+1) → Fin (n+1) → ℝ :=
    fun i j ↦ if i = j then 1 else sqrt (squaredLength (z i - z j))
  let a : Fin n → ℝ := fun j ↦ sqrt (squaredLength (z 0 - z j.succ))
  let b : Fin n → Fin n → ℝ := fun i j ↦
    if i = j then 1 else sqrt (squaredLength (z i.succ - z j.succ))
  have hzero : (∏ j, f 0 j) = ∏ j, a j := by
    rw [Fin.prod_univ_succ]
    simp only [f, a, if_true, one_mul]
    exact Finset.prod_congr rfl fun j _ ↦ if_neg (Ne.symm j.succ_ne_zero)
  have hrow (i : Fin n) : (∏ j, f i.succ j) = a i * ∏ j, b i j := by
    rw [Fin.prod_univ_succ]
    simp [f, b, a, length_sub_comm (z i.succ) (z 0)]
  unfold weight tailWeight
  change _ * (∏ i, ∏ j, f i j) = _ * (_ * (∏ i, ∏ j, b i j)) * _
  rw [Fin.sum_univ_succ, neg_add, exp_add, Fin.prod_univ_succ, hzero]
  simp_rw [hrow, Finset.prod_mul_distrib]
  have hsq : (∏ j, a j) * (∏ j, a j) =
      ∏ j : Fin n, squaredLength (z 0 - z j.succ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ Real.mul_self_sqrt (length_nonneg _)
  rw [← hsq]
  ring

lemma tailWeight_move (z : Config d n) (v : Fin d → ℝ) :
    tailWeight (z + move (n := n) v) = tailWeight z := by
  simp only [tailWeight, move_succ]

lemma weight_permute (z : Config d n) (e : Equiv.Perm (Fin (n+1))) :
    weight (fun i ↦ z (e i)) = weight z := by
  unfold weight
  rw [Equiv.sum_comp e (fun i ↦ squaredLength (z i))]
  congr 1
  calc
    _ = ∏ i, ∏ j, if e i = e j then 1 else sqrt (squaredLength (z (e i) - z (e j))) := by
      simp only [e.injective.eq_iff]
    _ = ∏ i, ∏ j, if e i = j then 1 else sqrt (squaredLength (z (e i) - z j)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact Equiv.prod_comp e
        (fun j ↦ if e i = j then (1 : ℝ) else sqrt (squaredLength (z (e i) - z j)))
    _ = _ := Equiv.prod_comp e
      (fun i ↦ ∏ j, if i = j then (1 : ℝ) else sqrt (squaredLength (z i - z j)))

def occupancy (R : ℝ) (z : Config d n) : ℕ :=
  ∑ i, if squaredLength (z i) ≤ R ^ 2 then 1 else 0

def near (R : ℝ) (z : Config d n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ squaredLength (z j.succ) ≤ R ^ 2

lemma occupancy_eq {R : ℝ} {z : Config d n}
    (hz : squaredLength (z 0) ≤ R ^ 2) : occupancy R z = 1 + (near R z).card := by
  classical
  unfold occupancy near
  rw [Fin.sum_univ_succ, if_pos hz, Finset.card_filter]

def radius (R : ℝ) : ℝ := 6 * R + 1

def energy (R : ℝ) : ℝ := 2 * (R ^ 2 + radius R ^ 2)

def averageWeight (a b : Fin d) (R : ℝ)
    (z : Config d n) : ℝ :=
  circleAverage (fun w ↦ weight (z + move (n := n) (shift a b w))) 0 (radius R)

lemma continuous_weight_move (a b : Fin d) (z : Config d n) :
    Continuous (fun w ↦ weight (z + move (n := n) (shift a b w))) :=
  (continuous_weight d n).comp (continuous_const.add (continuous_move.comp (continuous_shift a b)))

lemma averageWeight_nonneg (a b : Fin d) (R : ℝ) (z : Config d n) :
    0 ≤ averageWeight a b R z :=
  circleAverage_nonneg_of_nonneg fun w _ ↦ weight_nonneg (z + move (n := n) (shift a b w))

lemma weight_le_average {a b : Fin d} (hab : a ≠ b)
    {R : ℝ} (hR : 0 ≤ R) {z : Config d n} {k : ℕ}
    (hz : squaredLength (z 0) ≤ R ^ 2) (hk : k < occupancy R z) :
    weight z ≤ exp (energy R) / (2 : ℝ)^k * averageWeight a b R z := by
  classical
  let s := near R z
  let t := Finset.univ \ s
  let D := fun j : Fin n ↦ squaredLength (z 0 - z j.succ)
  let D' := fun (w : ℂ) (j : Fin n) ↦ squaredLength ((z 0 - z j.succ) + shift a b w)
  let A := exp (-energy R) * tailWeight z * ((2 : ℝ)^s.card * ∏ j ∈ s, D j)
  have ht (w : ℂ) : (∏ j : Fin n, D' w j) = (∏ j ∈ s, D' w j) * ∏ j ∈ t, D' w j :=
    (Finset.prod_sdiff (f := D' w) (Finset.subset_univ s)).symm.trans
      (mul_comm _ _)
  have hsplit : (∏ j : Fin n, D j) = (∏ j ∈ s, D j) * ∏ j ∈ t, D j :=
    (Finset.prod_sdiff (f := D) (Finset.subset_univ s)).symm.trans
      (mul_comm _ _)
  have hcont : Continuous (fun w ↦ ∏ j ∈ t, D' w j) :=
    continuous_finsetProd _ fun _ _ ↦
      (continuous_length d).comp (continuous_const.add (continuous_shift a b))
  have hfar : (∏ j ∈ t, D j) ≤ circleAverage (fun w ↦ ∏ j ∈ t, D' w j) 0 (radius R) := by
    let u : Fin n → ℂ := fun j ↦ ⟨(z 0 - z j.succ) a, (z 0 - z j.succ) b⟩
    let c : Fin n → ℝ := fun j ↦ ∑ l ∈ (Finset.univ.erase a).erase b, (z 0 - z j.succ) l ^ 2
    have hshift : shift a b 0 = 0 := by
      ext j
      simp [shift]
    have h₁ (j : Fin n) : D j = Complex.normSq (u j) + c j := by
      simpa only [hshift, add_zero, zero_add, D, u, c] using length_shift_add hab (z 0 - z j.succ) 0
    have h₂ (w : ℂ) (j : Fin n) : D' w j = Complex.normSq (w + u j) + c j :=
      length_shift_add hab (z 0 - z j.succ) w
    have hprod : (∏ j ∈ t, D j) = ∏ j ∈ t, (Complex.normSq (u j) + c j) :=
      Finset.prod_congr rfl fun j _ ↦ h₁ j
    have hfun : (fun w ↦ ∏ j ∈ t, D' w j) =
        (fun w ↦ ∏ j ∈ t, (Complex.normSq (w + u j) + c j)) :=
      funext fun w ↦ Finset.prod_congr rfl fun j _ ↦ h₂ w j
    rw [hprod, hfun]
    exact product_le_circleAverage t u c (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (exp_pos _).le (tailWeight_nonneg _))
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ length_nonneg _))
  have hmono :
      circleAverage (fun w ↦ A * ∏ j ∈ t, D' w j) 0 (radius R) ≤ averageWeight a b R z := by
    apply circleAverage_mono (circle_integrable_of_continuous (continuous_const.mul hcont) 0 _)
      (circle_integrable_of_continuous (continuous_weight_move a b z) 0 _)
    intro w hw
    have hr : 0 ≤ radius R := by unfold radius; linarith
    have hwr : ‖w‖ = radius R := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_nonneg hr] using hw
    have hv : squaredLength (shift a b w) = radius R ^ 2 := by rw [length_shift hab, hwr]
    have hnear (j : Fin n) (hj : j ∈ s) : 2 * D j ≤ D' w j := by
      have hj' : squaredLength (z j.succ) ≤ R ^ 2 := (Finset.mem_filter.mp hj).2
      have hD : D j ≤ 4 * R ^ 2 := by
        dsimp [D]
        linarith [length_sub_le (z 0) (z j.succ)]
      have h := length_sub_le ((z 0 - z j.succ) + shift a b w) (z 0 - z j.succ)
      rw [add_sub_cancel_left, hv] at h
      change radius R ^ 2 ≤ 2 * (D' w j + D j) at h
      have hrad : 24 * R ^ 2 ≤ radius R ^ 2 := by
        unfold radius
        nlinarith [sq_nonneg R]
      linarith
    have hprod : (2 : ℝ)^s.card * (∏ j ∈ s, D j) ≤ ∏ j ∈ s, D' w j := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _ ↦ mul_nonneg (by norm_num) (length_nonneg _)) hnear
    have hexp : exp (-energy R) ≤
        exp (-squaredLength (z 0 + shift a b w)) := by
      apply exp_le_exp.mpr
      unfold energy
      linarith [length_add_le (z 0) (shift a b w), hv]
    rw [weight_split, tailWeight_move, move_zero]
    simp only [move_succ, add_sub_right_comm]
    change A * (∏ j ∈ t, D' w j) ≤
      _ * _ * (∏ j : Fin n, D' w j)
    rw [ht]
    unfold A
    have hnearNonneg : 0 ≤ (2 : ℝ)^s.card * ∏ j ∈ s, D j :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ length_nonneg _)
    have hfarNonneg : 0 ≤ ∏ j ∈ t, D' w j :=
      Finset.prod_nonneg fun _ _ ↦ length_nonneg _
    have hright : 0 ≤ exp (-squaredLength (z 0 + shift a b w)) * tailWeight z :=
      mul_nonneg (exp_pos _).le (tailWeight_nonneg _)
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hexp (tailWeight_nonneg z))
        hprod hnearNonneg hright) hfarNonneg
    exact h.trans_eq (mul_assoc _ _ _)
  have hscaled : exp (-energy R) * (2 : ℝ)^k * weight z ≤
      averageWeight a b R z := by
    calc
      _ ≤ A * ∏ j ∈ t, D j := by
        have hx : exp (-squaredLength (z 0)) ≤ 1 :=
          exp_le_one_iff.mpr (neg_nonpos.mpr (length_nonneg _))
        have hcard : k ≤ s.card := by
          change k ≤ (near R z).card
          rw [occupancy_eq hz] at hk
          omega
        have hp : (2 : ℝ)^k ≤ 2^s.card := pow_le_pow_right₀ (by norm_num) hcard
        rw [weight_split, hsplit]
        unfold A
        have H : (2 : ℝ)^k * exp (-squaredLength (z 0)) ≤ 2^s.card := by
          calc
            _ ≤ 2^k * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
            _ ≤ _ := by simpa using hp
        have hs : 0 ≤ ∏ j ∈ s, D j := Finset.prod_nonneg fun _ _ ↦ length_nonneg _
        have ht' : 0 ≤ ∏ j ∈ t, D j := Finset.prod_nonneg fun _ _ ↦ length_nonneg _
        have hconstant : 0 ≤ exp (-energy R) * tailWeight z :=
          mul_nonneg (exp_pos _).le (tailWeight_nonneg _)
        calc
          _ = (exp (-energy R) * tailWeight z) *
              (((2 : ℝ)^k * exp (-squaredLength (z 0))) *
                (∏ j ∈ s, D j) * ∏ j ∈ t, D j) := by ring
          _ ≤ (exp (-energy R) * tailWeight z) *
              ((2 : ℝ)^s.card * (∏ j ∈ s, D j) * ∏ j ∈ t, D j) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H hs) ht') hconstant
          _ = _ := by ring
      _ ≤ A * circleAverage (fun w ↦ ∏ j ∈ t, D' w j) 0 (radius R) :=
        mul_le_mul_of_nonneg_left hfar hA
      _ = circleAverage (fun w ↦ A * ∏ j ∈ t, D' w j) 0 (radius R) :=
        (circleAverage_fun_smul (a := A)).symm
      _ ≤ _ := hmono
  calc
    weight z = (exp (energy R) / (2 : ℝ)^k) *
        (exp (-energy R) * (2 : ℝ)^k * weight z) := by
      rw [exp_neg]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (by positivity)

lemma averageWeight_integral (a b : Fin d) (R : ℝ) :
    Integrable (averageWeight (n := n) a b R) ∧
      (∫ z : Config d n, averageWeight a b R z) = partition d n := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  let v : ℝ → Config d n := fun θ ↦ move (shift a b (circleMap 0 (radius R) θ))
  let F : ℝ → Config d n → ℝ := fun θ z ↦ weight (z + v θ)
  have hv : Continuous v := continuous_move.comp ((continuous_shift a b).comp (continuous_circleMap 0 (radius R)))
  have hF : Continuous (Function.uncurry F) :=
    (continuous_weight d n).comp (continuous_snd.add (hv.comp continuous_fst))
  have hrow (θ : ℝ) : Integrable (F θ) :=
    (measurePreserving_add_right volume (v θ)).integrable_comp_of_integrable (integrable_weight d n)
  have hmass (θ : ℝ) : (∫ z, F θ z) = partition d n :=
    integral_add_right_eq_self weight (v θ)
  have : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hprod : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hrow, ?_⟩
    have hnorm (θ : ℝ) (z : Config d n) : ‖F θ z‖ = F θ z :=
      Real.norm_of_nonneg (weight_nonneg _)
    change Integrable (fun θ ↦ ∫ z, ‖F θ z‖) μ
    simp_rw [hnorm, hmass]
    exact integrable_const _
  have havg (z : Config d n) : averageWeight a b R z =
      (2 * π)⁻¹ * ∫ θ, F θ z ∂μ := by
    simp [averageWeight, circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      smul_eq_mul, μ, F, v]
  rw [show averageWeight a b R = fun z : Config d n ↦
    (2 * π)⁻¹ * ∫ θ, F θ z ∂μ from funext havg]
  refine ⟨hprod.integral_prod_right.const_mul ((2 * π)⁻¹), ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hprod]
  simp_rw [hmass]
  have hμ : μ.real univ = 2 * π := by
    simp [μ, measureReal_def, Real.volume_Ioc, Real.pi_pos.le]
  rw [integral_const, hμ, smul_eq_mul]
  field_simp

def inside (R : ℝ) (i : Fin (n+1)) : Set (Config d n) :=
  {z | squaredLength (z i) ≤ R ^ 2}

lemma measurable_inside (R : ℝ) (i : Fin (n+1)) :
    MeasurableSet (inside (d := d) R i) :=
  measurableSet_le ((continuous_length d).comp (continuous_apply i)).measurable measurable_const

lemma measurable_occupancy (R : ℝ) :
    Measurable (occupancy (d := d) (n := n) R) := by
  classical
  unfold occupancy
  exact Finset.measurable_sum _ (fun i _ ↦
    Measurable.ite (measurable_inside R i) measurable_const measurable_const)

lemma occupancy_permute (R : ℝ) (z : Config d n)
    (e : Equiv.Perm (Fin (n+1))) : occupancy R (fun i ↦ z (e i)) = occupancy R z := by
  unfold occupancy
  exact Equiv.sum_comp e (fun i ↦ if squaredLength (z i) ≤ R ^ 2 then (1 : ℕ) else 0)

lemma inside_integral_eq (R : ℝ) (i : Fin (n+1))
    (T : Set (Config d n))
    (hT : ∀ (e : Equiv.Perm (Fin (n+1))) (z : Config d n),
      (fun j ↦ z (e j)) ∈ T ↔ z ∈ T) :
    (∫ z, (inside R i ∩ T).indicator weight z) =
      ∫ z, (inside R 0 ∩ T).indicator weight z := by
  classical
  let σ := Equiv.swap (0 : Fin (n+1)) i
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) ↦ Fin d → ℝ) σ).symm
  have hmeas : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft _ σ).symm
  rw [← hmeas.integral_comp' ((inside R 0 ∩ T).indicator weight)]
  apply integral_congr_ae
  filter_upwards with z
  have he : e z = fun j ↦ z (σ j) := rfl
  have hσ : σ 0 = i := Equiv.swap_apply_left 0 i
  rw [he]
  simp only [Set.indicator, Set.mem_inter_iff, inside, Set.mem_ofPred_eq, hσ, hT, weight_permute]

lemma cdf_bound {a b : Fin d} (hab : a ≠ b)
    {R : ℝ} (hR : 0 ≤ R) (k : ℕ) (hZ : 0 < partition d n) :
    radialCDF d n R ≤ (k : ℝ) / (n + 1) + exp (energy R) / (2 : ℝ)^k := by
  classical
  let T : Set (Config d n) := {z | k < occupancy R z}
  let I (i : Fin (n+1)) := (inside (d := d) R i).indicator (weight (n := n))
  let H (i : Fin (n+1)) := (inside (d := d) R i ∩ T).indicator weight
  let C : ℝ := exp (energy R) / (2 : ℝ)^k
  have hT : MeasurableSet T := measurableSet_lt measurable_const (measurable_occupancy R)
  have hI (i : Fin (n+1)) : Integrable (I i) :=
    (integrable_weight d n).indicator (measurable_inside R i)
  have hH (i : Fin (n+1)) : Integrable (H i) :=
    (integrable_weight d n).indicator ((measurable_inside R i).inter hT)
  have hIeq (i : Fin (n+1)) : (∫ z, I i z) = ∫ z, I 0 z := by
    simpa [I] using inside_integral_eq (d := d) R i Set.univ (fun _ _ ↦ by simp)
  have hHeq (i : Fin (n+1)) : (∫ z, H i z) = ∫ z, H 0 z :=
    inside_integral_eq R i T (fun σ z ↦ by
      change (k < occupancy R (fun j ↦ z (σ j))) ↔ k < occupancy R z
      rw [occupancy_permute])
  have hcount (z : Config d n) :
      (∑ i, I i z) ≤ (k : ℝ) * weight z + ∑ i, H i z := by
    by_cases hz : z ∈ T
    · have heq (i : Fin (n+1)) : I i z = H i z := by simp [I, H, Set.indicator, hz]
      simp only [← heq, le_add_iff_nonneg_left]
      exact mul_nonneg (by positivity) (weight_nonneg z)
    · have hsmall : occupancy R z ≤ k := le_of_not_gt hz
      have hsum : (∑ i, I i z) = (occupancy R z : ℝ) * weight z := by
        unfold I occupancy
        rw [Nat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hzi : squaredLength (z i) ≤ R ^ 2 <;> simp [inside, Set.indicator, hzi]
      simp only [H, Set.indicator, Set.mem_inter_iff, hz, and_false, if_false,
        Finset.sum_const_zero, add_zero, hsum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (weight_nonneg z)
  have htotal : (n + 1 : ℝ) * (∫ z, I 0 z) ≤
      k * partition d n + (n + 1 : ℝ) * (∫ z, H 0 z) := by
    have h := integral_mono
      (integrable_finsetSum Finset.univ fun i _ ↦ hI i)
      (((integrable_weight d n).const_mul (k : ℝ)).add
        (integrable_finsetSum Finset.univ fun i _ ↦ hH i)) hcount
    change (∫ z, ∑ i, I i z) ≤ (∫ z, (k : ℝ) * weight z + ∑ i, H i z) at h
    rw [integral_add ((integrable_weight d n).const_mul (k : ℝ))
      (integrable_finsetSum Finset.univ fun i _ ↦ hH i), integral_const_mul,
      integral_finsetSum _ (fun i _ ↦ hI i), integral_finsetSum _ (fun i _ ↦ hH i)] at h
    simpa [hIeq, hHeq, partition] using h
  have hheavy : (∫ z, H 0 z) ≤ C * partition d n := by
    obtain ⟨havg, havg_eq⟩ := averageWeight_integral (n := n) a b R
    rw [← havg_eq, ← integral_const_mul]
    apply integral_mono (hH 0) (havg.const_mul C)
    intro z
    by_cases hz : z ∈ inside R (0 : Fin (n+1)) ∩ T
    · rw [show H 0 z = weight z by exact Set.indicator_of_mem hz _]
      exact weight_le_average hab hR hz.1 hz.2
    · rw [show H 0 z = 0 by exact Set.indicator_of_notMem hz _]
      exact mul_nonneg (by dsimp [C]; positivity) (averageWeight_nonneg a b R z)
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hcap : (∫ z, I 0 z) = ∫ z in inside (d := d) R (0 : Fin (n+1)), weight z :=
    integral_indicator (measurable_inside R 0)
  change (∫ z in inside (d := d) R (0 : Fin (n+1)), weight z) / partition d n ≤ _
  rw [← hcap]
  apply (div_le_iff₀ hZ).2
  apply le_of_mul_le_mul_left ?_ hN
  calc
    _ ≤ k * partition d n + (n + 1 : ℝ) * (∫ z, H 0 z) := htotal
    _ ≤ k * partition d n + (n + 1 : ℝ) * (C * partition d n) := by gcongr
    _ = _ := by
      change _ = (n + 1 : ℝ) * (((k : ℝ) / (n + 1) + C) * partition d n)
      field_simp

lemma cdf_nonneg (d n : ℕ) (R : ℝ) (hZ : 0 < partition d n) :
    0 ≤ radialCDF d n R :=
  div_nonneg (integral_nonneg fun z ↦ weight_nonneg z) hZ.le

lemma radial_limit (hd : 3 ≤ d) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ ↦ radialCDF d n R) atTop (𝓝 0) := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    change (0 : ℕ) = 1 at this
    omega
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * exp (energy R) / ε)
  have hkpow : (k : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
  have hkε : exp (energy R) / (2 : ℝ)^k < ε / 2 := by
    have h := (div_lt_iff₀ hε).1 (hk.trans_le hkpow)
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).2
    nlinarith only [h]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (k : ℝ) / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : (k : ℝ) / (n + 1) < ε / 2 := by
    have h := (div_lt_iff₀ hε).1 (lt_of_lt_of_le hN (by linarith : (N : ℝ) ≤ n + 1))
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
    nlinarith only [h]
  have hp : 0 < partition d n := partition_pos hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdf_nonneg d n R hp)]
  linarith [cdf_bound hab hR k hp]

end OMA.S_mo_58111

theorem OMA.solution : type_of% @OMA.S_mo_58111.main := by
  intro d hd
  exact ⟨fun n ↦ ⟨OMA.S_mo_58111.integrable_weight d n, OMA.S_mo_58111.partition_pos hd⟩,
    OMA.S_mo_58111.radial_limit hd⟩

end
