import OMAStatements.S_mo_197894

/-!
# From local probabilities of longest increasing subsequences to increments

Credit: @PythonProgrammer77

The two inputs are a uniform local expansion on the integer grid and a
quadrature estimate for Schwartz functions. Neither involves a difference
of two permutation sizes. Taking the local expansion far enough allows
direct differencing with a vanishing error, even without discrete concavity.
-/

namespace OMA.R_mo_197894_R2
open Filter OMA.S_mo_197894
open scoped Topology Classical

/-- Uniform local expansion. The profiles use the right endpoint of each bin. -/
def H1 : Prop :=
  ∃ f : ℕ → SchwartzMap ℝ ℝ,
    (∫ x : ℝ, x * f 1 x) = 1/2 ∧
    (∫ x : ℝ, x * f 2 x) = (∫ x : ℝ, x^2 * f 0 x) / 60 ∧
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range (n+1),
      let t := ((k : ℝ) - 2 * Real.sqrt n) / scale n
      let mass := (∑ π : Equiv.Perm (Fin n), if lis π = k then (1 : ℝ) else 0) / n.factorial
      |mass - ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * (f j t / scale n)| ≤
        (scale n)⁻¹ ^ 25

/-- A shifted mesh rule for a single rapidly decreasing function. -/
def H2 : Prop :=
  ∀ (g : SchwartzMap ℝ ℝ) (p : ℕ), Tendsto (fun n : ℕ =>
    (scale n)^6 * ((∑ k ∈ Finset.range (n+1),
      let t := ((k : ℝ) - 2 * Real.sqrt n) / scale n
      t^p * (g t / scale n)) - ∫ x : ℝ, x^p * g x)) atTop (𝓝 0)

section
-- The scale identities and average_scaled_eq are from @UlteriorAI.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-197894.R1.lean (via LTS Wiki)
private lemma scale_pow (n k : ℕ) : scale n ^ k = (n : ℝ) ^ (1/6 * k : ℝ) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]

private lemma scale_six (n : ℕ) : scale n ^ 6 = n := by
  rw [scale_pow]
  norm_num

private lemma scale_three (n : ℕ) : scale n ^ 3 = Real.sqrt n := by
  rw [scale_pow, Real.sqrt_eq_rpow]
  norm_num

private lemma scale_five (n : ℕ) : scale n ^ 5 = (n : ℝ) ^ (5/6 : ℝ) := by
  rw [scale_pow]
  congr 1
  norm_num

private lemma scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

private lemma average_scaled_eq (n : ℕ) :
    average n (scaled n) = (mean n - 2 * Real.sqrt n) / scale n := by
  classical
  unfold mean average scaled
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma shrink : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))

private lemma moment (p n : ℕ) :
    average n (fun π => (scaled n π)^p) =
    ∑ k ∈ Finset.range (n+1),
      (((k:ℝ) - 2 * Real.sqrt n) / scale n)^p *
      ((∑ π : Equiv.Perm (Fin n), if lis π = k then (1:ℝ) else 0) / n.factorial) := by
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold average
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  have hn : lis π ≤ n := by
    unfold lis
    refine Finset.sup_le fun S _ => ?_
    split
    · simpa using Finset.card_le_univ S
    · exact Nat.zero_le _
  have hm : lis π ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  simp [mul_ite, hm, scaled]

private lemma weight {n k p : ℕ} (hn : 0 < n) (hk : k ≤ n) (hp : p ≤ 2) :
    |(((k:ℝ) - 2 * Real.sqrt n) / scale n)^p| ≤ 9 * (scale n)^12 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hs : 1 ≤ scale n := Real.one_le_rpow h (by norm_num)
  have hr : Real.sqrt n ≤ (n:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hu : |((k:ℝ) - 2 * Real.sqrt n) / scale n| ≤ 3 * n := by
    rw [abs_div, abs_of_pos (scale_pos hn), div_le_iff₀ (scale_pos hn)]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (by positivity)]
    nlinarith
  rw [abs_pow]
  calc
    _ ≤ (3*(n:ℝ))^p := pow_le_pow_left₀ (abs_nonneg _) hu _
    _ ≤ (3*(n:ℝ))^2 := pow_le_pow_right₀ (by linarith) hp
    _ = _ := by rw [show 12 = 6 * 2 from rfl, pow_mul, scale_six]; ring

private lemma local_error (p : ℕ) (hp : p ≤ 2)
    (q : ℕ → ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range (n+1),
      |(∑ π : Equiv.Perm (Fin n), if lis π = k then (1:ℝ) else 0) / n.factorial -
        q n k| ≤ (scale n)⁻¹ ^ 25) :
    Tendsto (fun n => scale n ^ 6 * (average n (fun π => (scaled n π)^p) -
      ∑ k ∈ Finset.range (n+1), (((k:ℝ) - 2 * Real.sqrt n) / scale n)^p * q n k))
        atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht : Tendsto (fun n => 18 * (scale n)⁻¹) atTop (𝓝 0) := by
    simpa using shrink.const_mul 18
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hq, eventually_gt_atTop 0] with n hq hn
  have hs := scale_pos hn
  simp only [Function.comp_apply, moment, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (pow_pos hs 6)]
  calc
    _ ≤ scale n ^ 6 * ∑ _k ∈ Finset.range (n+1), 9 * scale n ^ 12 * (scale n)⁻¹ ^ 25 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (weight hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hp)
        (hq k hk) (abs_nonneg _) (by positivity)
    _ ≤ scale n ^ 6 * (2 * scale n ^ 6 * (9 * scale n ^ 12 * (scale n)⁻¹ ^ 25)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [scale_six]
      norm_cast
      omega
    _ = _ := by field_simp; ring

private lemma asymptotic_moment
    (h : H2) (f : ℕ → SchwartzMap ℝ ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range (n+1),
      let t := ((k : ℝ) - 2 * Real.sqrt n) / scale n
      let mass := (∑ π : Equiv.Perm (Fin n), if lis π = k then (1 : ℝ) else 0) / n.factorial
      |mass - ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * (f j t / scale n)| ≤
        (scale n)⁻¹ ^ 25)
    (p : ℕ) (hp : p ≤ 2) :
    Tendsto (fun n => (scale n)^6 * (average n (fun π => (scaled n π)^p) -
      ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * ∫ x : ℝ, x^p * f j x))
        atTop (𝓝 0) := by
  let t := fun (n k : ℕ) => ((k:ℝ) - 2 * Real.sqrt n) / scale n
  let q := fun n k => ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * (f j (t n k) / scale n)
  have hu := local_error p hp q hf
  let e := fun (j n : ℕ) => (scale n)⁻¹ ^ j *
    ((scale n)^6 * ((∑ k ∈ Finset.range (n+1), t n k ^ p * (f j (t n k) / scale n)) -
      ∫ x : ℝ, x^p * f j x))
  have hv : Tendsto (fun n => ∑ j ∈ Finset.range 25, e j n) atTop (𝓝 0) := by
    have hz : ∀ j ∈ Finset.range 25, Tendsto (e j) atTop (𝓝 0) := by
      intro j _
      simpa [e, t] using (shrink.pow j).mul (h (f j) p)
    simpa using tendsto_finsetSum (Finset.range 25) hz
  have hw := hu.add hv
  rw [add_zero] at hw
  refine hw.congr' (Eventually.of_forall fun n => ?_)
  have he :
      (∑ k ∈ Finset.range (n+1), t n k ^ p * q n k) =
      ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j *
        ∑ k ∈ Finset.range (n+1), t n k ^ p * (f j (t n k) / scale n) := by
    simp only [q, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have he' : (∑ j ∈ Finset.range 25, e j n) =
      (scale n)^6 * ((∑ k ∈ Finset.range (n+1), t n k ^ p * q n k) -
        ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * ∫ x : ℝ, x^p * f j x) := by
    rw [he, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    dsimp only [e]
    ring
  rw [he']
  dsimp only [t]
  ring

private lemma asymptotic_limit (v c : ℕ → ℝ)
    (h : Tendsto (fun n => (scale n)^6 * (v n -
      ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * c j)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 (c 0)) := by
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * c j)
      atTop (𝓝 (c 0)) := by
    have ht := tendsto_finsetSum (Finset.range 25)
      (fun (j : ℕ) _ => (shrink.pow j).mul_const (c j))
    simpa [Finset.sum_range_succ'] using ht
  have ht := ((shrink.pow 6).mul h).add hsum
  rw [mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs := scale_pos hn
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul, sub_add_cancel]

private lemma asymptotic_second (v c : ℕ → ℝ)
    (h : Tendsto (fun n => (scale n)^6 * (v n -
      ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * c j)) atTop (𝓝 0)) :
    Tendsto (fun n => scale n ^ 2 * (v n - c 0 - (scale n)⁻¹ * c 1))
      atTop (𝓝 (c 2)) := by
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range 23, (scale n)⁻¹ ^ j * c (2+j))
      atTop (𝓝 (c 2)) := by
    have ht := tendsto_finsetSum (Finset.range 23)
      (fun (j : ℕ) _ => (shrink.pow j).mul_const (c (2+j)))
    simpa [Finset.sum_range_succ'] using ht
  have ht := ((shrink.pow 4).mul h).add hsum
  rw [mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs := scale_pos hn
  have he : (∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * c j) =
      c 0 + (scale n)⁻¹ * c 1 +
      (scale n)⁻¹ ^ 2 * ∑ j ∈ Finset.range 23, (scale n)⁻¹ ^ j * c (2+j) := by
    rw [show 25 = 2 + 23 from rfl, Finset.sum_range_add]
    simp only [Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0, Finset.sum_range_zero,
      pow_zero, one_mul, zero_add, pow_one, Finset.mul_sum, pow_add, mul_assoc]
  rw [he]
  field_simp
  ring

private lemma quotient :
    Tendsto (fun n => scale (n+1) / scale n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1) / n) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    field_simp
  have hr := ht.rpow_const (p := 1/6) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hr
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  simp only [scale, Nat.cast_add, Nat.cast_one, Real.div_rpow (by positivity : (0:ℝ) ≤ n+1)
    (Nat.cast_nonneg n)]

private lemma sixth_step :
    Tendsto (fun n => (scale n)^5 * (scale (n+1) - scale n)) atTop (𝓝 (1/6)) := by
  have ht := (((((quotient.pow 5).add (quotient.pow 4)).add (quotient.pow 3)).add
    (quotient.pow 2)).add quotient).add_const 1
  norm_num at ht
  have hv := ht.inv₀ (by norm_num)
  rw [one_div]
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let x := scale n
  let y := scale (n+1)
  have hx : 0 < x := scale_pos hn
  have hy : 0 < y := scale_pos (by omega)
  have he : y^6 - x^6 = 1 := by
    unfold x y
    rw [scale_six, scale_six]
    push_cast
    ring
  change ((y/x)^5 + (y/x)^4 + (y/x)^3 + (y/x)^2 + y/x + 1)⁻¹ =
    x^5 * (y-x)
  rw [← one_div, div_eq_iff (by positivity)]
  field_simp
  linear_combination -he

private lemma square_step :
    Tendsto (fun n => (scale n)^5 *
      (2 * Real.sqrt (n+1:ℕ) - 2 * Real.sqrt n - (Real.sqrt n)⁻¹))
      atTop (𝓝 0) := by
  have ht := ((shrink.pow 4).neg).div (((quotient.pow 3).add_const 1).pow 2)
    (by norm_num)
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← scale_three, ← scale_three]
  let x := scale n
  let y := scale (n+1)
  have hx : 0 < x := scale_pos hn
  have hy : 0 < y := scale_pos (by omega)
  have he : y^6 - x^6 = 1 := by
    unfold x y
    rw [scale_six, scale_six]
    push_cast
    ring
  change -(x ^ 4)⁻¹ / ((y/x)^3 + 1)^2 = x^5 * (2*y^3 - 2*x^3 - (x^3)⁻¹)
  calc
    _ = x^5 * (2/(y^3+x^3) - (x^3)⁻¹) := by
      field_simp
      linear_combination he
    _ = _ := by
      have hz : 2/(y^3+x^3) = 2*y^3 - 2*x^3 := by
        field_simp
        linear_combination -he
      rw [hz]

private lemma small_step (j : ℕ) :
    Tendsto (fun n => (scale n)^5 * ((scale (n+1))⁻¹ ^ j - (scale n)⁻¹ ^ j))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n => (scale (n+1))⁻¹) atTop (𝓝 0) :=
    shrink.comp (tendsto_add_atTop_nat 1)
  have hs : Tendsto (fun n => (scale n)^5 * ((scale (n+1))⁻¹ - (scale n)⁻¹))
      atTop (𝓝 0) := by
    have ht := ((sixth_step.neg.mul hn).mul shrink)
    simp only [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hp
    have h1 := scale_pos hp
    have h2 := scale_pos (show 0 < n+1 by omega)
    field_simp
    ring
  have ht := (tendsto_finsetSum (Finset.range j)
    (fun i _ => (hn.pow i).mul (shrink.pow (j-1-i)))).mul hs
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← geom_sum₂_mul]
  ring

private lemma expansion_step (c : ℕ → ℝ)
    (h : Tendsto (fun n => (scale n)^6 * (average n (scaled n) -
      ∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * c j)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)^(5/6 : ℝ) *
      (mean (n+1) - mean n - (Real.sqrt n)⁻¹)) atTop (𝓝 (c 0 / 6)) := by
  let tail := fun n => ∑ j ∈ Finset.range 24, (scale n)⁻¹ ^ j * c (j+1)
  let r := fun n => mean n - 2 * Real.sqrt n - scale n * c 0 - tail n
  have hr : Tendsto (fun n => (scale n)^5 * r n) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs := scale_pos hn
    have he : (∑ j ∈ Finset.range 25, (scale n)⁻¹ ^ j * c j) =
        (scale n)⁻¹ * tail n + c 0 := by
      rw [Finset.sum_range_succ']
      simp only [tail, Finset.mul_sum, pow_succ', pow_zero, one_mul, mul_assoc]
    rw [average_scaled_eq, he]
    dsimp only [r]
    field_simp
    ring
  have hr' : Tendsto (fun n => (scale n)^5 * r (n+1)) atTop (𝓝 0) := by
    have hv := ((quotient.inv₀ one_ne_zero).pow 5).mul (hr.comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hy := scale_pos (show 0 < n+1 by omega)
    simp only [Function.comp_apply, inv_div]
    field_simp
  have ht : Tendsto (fun n => (scale n)^5 * (tail (n+1) - tail n))
      atTop (𝓝 0) := by
    have hv := tendsto_finsetSum (Finset.range 24)
      (fun j _ => (small_step j).mul_const (c (j+1)))
    simp only [zero_mul, Finset.sum_const_zero] at hv
    refine hv.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [tail]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hv := (((square_step.add (sixth_step.mul_const (c 0))).add ht).add hr').sub hr
  rw [zero_add, add_zero, add_zero, sub_zero, show (1:ℝ)/6 * c 0 = c 0/6 by ring] at hv
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [r]
  rw [← scale_five]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_197894.main := by
  rintro ⟨f, hf1, hf2, hf⟩ hq
  let c := fun j => ∫ x : ℝ, x * f j x
  let b := fun j => ∫ x : ℝ, x^2 * f j x
  have hu := asymptotic_moment hq f hf 1 (by decide)
  simp only [pow_one] at hu
  have hv := asymptotic_moment hq f hf 2 (by decide)
  refine ⟨c 0, b 0, asymptotic_limit (fun n => average n (scaled n)) c hu,
    asymptotic_limit (fun n => average n (fun π => (scaled n π)^2)) b hv,
    ?_, expansion_step c hu⟩
  have ht := asymptotic_second (fun n => average n (scaled n)) c hu
  rw [show c 2 = b 0 / 60 from hf2] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs := scale_pos hn
  rw [average_scaled_eq, show c 1 = 1/2 from hf1]
  field_simp

end
end OMA.R_mo_197894_R2
