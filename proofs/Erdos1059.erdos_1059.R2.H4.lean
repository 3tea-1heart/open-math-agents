import OMAReductions.R_Erdos1059_erdos_1059_R2
import Mathlib
/-! Adapted from Johan Land, https://github.com/beetree/math_erdos_1059
   Prime avoidance for a sparse set of shifts (2026).
   Changes: specialized, pruned, combined and ported to Lean 4.33.1.
   阶乘增长与素数区间求和采用上述形式化中的引理。
   这里用 Chebyshev 的初等估计代替素数定理。令 T = m!，在七个相邻区间
   (2X, 3X] 中选取一个，其中 X = (3/2)^j T，0 ≤ j < 7。
   对充分大的 m，所有候选区间都落在 m! 与 (m+1)! 之间。 -/
namespace Erdos1059.Analytic
open Asymptotics Filter Real Topology Chebyshev
open scoped Chebyshev
noncomputable def primeWindowMass (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊), Real.log p
theorem primeWindowMass_eq_theta_sub_theta (X : ℝ) :
    primeWindowMass X = θ (3 * X) - θ (2 * X) := by
  by_cases hX : X < 0
  · have h2 : 2 * X < 0 := by linarith
    have h3 : 3 * X < 0 := by linarith
    have f2 : ⌊2 * X⌋₊ = 0 := Nat.floor_of_nonpos h2.le
    have f3 : ⌊3 * X⌋₊ = 0 := Nat.floor_of_nonpos h3.le
    unfold primeWindowMass theta
    rw [f2, f3]
    simp
  · have hX_ge : 0 ≤ X := not_lt.mp hX
    have h23 : 2 * X ≤ 3 * X := by linarith
    have f_le : ⌊2 * X⌋₊ ≤ ⌊3 * X⌋₊ := Nat.floor_le_floor h23
    unfold primeWindowMass theta
    have h_union : Finset.Ioc 0 ⌊3 * X⌋₊ = Finset.Ioc 0 ⌊2 * X⌋₊ ∪ Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊ :=
      (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) f_le).symm
    have h_disj : Disjoint (Finset.Ioc 0 ⌊2 * X⌋₊) (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊) :=
      Finset.Ioc_disjoint_Ioc_of_le (le_refl _)
    have h_filter : Finset.filter Nat.Prime (Finset.Ioc 0 ⌊3 * X⌋₊) =
        Finset.filter Nat.Prime (Finset.Ioc 0 ⌊2 * X⌋₊) ∪ Finset.filter Nat.Prime (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊) := by
      rw [h_union, Finset.filter_union]
    have h_filter_disj : Disjoint (Finset.filter Nat.Prime (Finset.Ioc 0 ⌊2 * X⌋₊))
        (Finset.filter Nat.Prime (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊)) :=
      h_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [h_filter, Finset.sum_union h_filter_disj]
    ring
open scoped Classical
theorem log_factorial_lower_bound (b m : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    ((m - b : ℕ) : ℝ) * Real.log (b : ℝ) ≤
      Real.log (Nat.factorial m : ℝ) := by
  have hpow : b ^ (m - b) ≤ Nat.factorial m := by
    calc
      b ^ (m - b) = 1 * b ^ (m - b) := by simp
      _ ≤ Nat.factorial b * b ^ (m - b) :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos b)
      _ ≤ Nat.factorial m := Nat.factorial_mul_pow_sub_le_factorial hbm
  have hpowR : (b : ℝ) ^ (m - b) ≤ (Nat.factorial m : ℝ) := by
    exact_mod_cast hpow
  have hbR : 0 < (b : ℝ) := by positivity
  have hlog := Real.log_le_log (pow_pos hbR (m - b)) hpowR
  simpa only [Real.log_pow] using hlog
theorem factorial_isLittleO_log_factorial :
    (fun m : ℕ => (m : ℝ)) =o[atTop]
      (fun m : ℕ => Real.log (Nat.factorial m : ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  obtain ⟨b, hb⟩ := exists_nat_gt (Real.exp (2 / c) + 1)
  have hbR : (1 : ℝ) < (b : ℝ) := by
    have := Real.exp_pos (2 / c)
    linarith
  have hbNat : 1 ≤ b := by
    have : 1 < b := by exact_mod_cast hbR
    omega
  have hlogb : 2 / c ≤ Real.log (b : ℝ) := by
    have hbe : Real.exp (2 / c) ≤ (b : ℝ) := by linarith
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hbe
  have hclog : 2 ≤ c * Real.log (b : ℝ) := by
    have h := (div_le_iff₀ hc).mp hlogb
    nlinarith
  apply Filter.eventually_atTop.2
  refine ⟨2 * b, ?_⟩
  intro m hm
  have hbm : b ≤ m := by omega
  have hmR : 2 * (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmSub : (m : ℝ) ≤ 2 * ((m - b : ℕ) : ℝ) := by
    rw [Nat.cast_sub hbm]
    linarith
  have hscale : 2 * ((m - b : ℕ) : ℝ) ≤
      c * (((m - b : ℕ) : ℝ) * Real.log (b : ℝ)) := by
    calc
      _ ≤ (c * Real.log (b : ℝ)) * ((m - b : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hclog (by positivity)
      _ = _ := by ring
  have hlogfac := log_factorial_lower_bound b m hbNat hbm
  have hscaled := mul_le_mul_of_nonneg_left hlogfac (le_of_lt hc)
  have hfinal : (m : ℝ) ≤ c * Real.log (Nat.factorial m : ℝ) :=
    le_trans hmSub (le_trans hscale hscaled)
  have hnonneg : 0 ≤ Real.log (Nat.factorial m : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.factorial_pos m)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ)), Real.norm_of_nonneg hnonneg]
  exact hfinal
-- An elementary substitute for a uniform prime number theorem in short windows.
private theorem theta_upper {X : ℝ} (hx : 0 ≤ X) : θ X ≤ 3 / 2 * X := by
  refine (theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right ?_ hx)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

private theorem theta_lower : ∀ᶠ X : ℝ in atTop, 3 / 5 * X ≤ θ X := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 100)
  filter_upwards [he, eventually_ge_atTop (100 : ℝ)] with X hl hx
  have h1 : 1 ≤ X := by linarith
  have h0 : 0 < X := by linarith
  have hlog : Real.log X ≤ (1 / 100) * √X := by
    rw [Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)] at hl
    simpa only [Real.sqrt_eq_rpow] using hl
  have hlog2 : Real.log (X + 2) ≤ Real.log X + Real.log X := by
    rw [← Real.log_mul h0.ne' h0.ne']
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hs : √X * Real.log X ≤ X / 100 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg X), Real.sq_sqrt h0.le]
  have hr : Real.log X ≤ √X * Real.log X :=
    le_mul_of_one_le_left (Real.log_nonneg h1) (Real.one_le_sqrt.mpr h1)
  have ht := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.mpr h1)
  linarith [theta_ge' h1]

-- If each of the seven adjacent windows had mass less than X/2, theta
-- at the last endpoint would be too small for Chebyshev's lower bound.
private theorem good_window : ∀ᶠ T : ℝ in atTop,
    ∃ X : ℝ, T ≤ X ∧ X ≤ 20*T ∧ X / 2 ≤ primeWindowMass X ∧ primeWindowMass X ≤ 5*X := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp theta_lower
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop A] with T hT hTA
  have hex : ∃ X : ℝ, T ≤ X ∧ X ≤ 20*T ∧ X / 2 ≤ primeWindowMass X := by
    by_contra! h
    have hr : ∀ j : ℕ, j ≤ 7 →
        θ (2 * ((3/2 : ℝ)^j * T)) ≤ (3/2 : ℝ)^j * T + 2*T := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [pow_zero, one_mul]
        linarith [theta_upper (X := 2*T) (by positivity)]
      | succ j ih =>
        intro hj
        let X := (3/2 : ℝ)^j * T
        have hX : T ≤ X :=
          le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num))
        have hY : X ≤ 20*T := by
          refine mul_le_mul_of_nonneg_right ?_ hT.le
          exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3/2)
            (show j ≤ 7 by omega)).trans (by norm_num)
        have hstep := h X hX hY
        rw [primeWindowMass_eq_theta_sub_theta] at hstep
        rw [pow_succ, show 2 * ((3/2 : ℝ)^j * (3/2) * T) = 3*X by unfold X; ring]
        have hprev : θ (2*X) ≤ X + 2*T := ih (by omega)
        change θ (3*X) ≤ (3/2 : ℝ)^j * (3/2) * T + 2*T
        unfold X at *
        linarith
    linarith [hr 7 le_rfl, hA (2 * ((3/2 : ℝ)^7 * T)) (by linarith)]
  obtain ⟨X, hx, hy, hm⟩ := hex
  refine ⟨X, hx, hy, hm, ?_⟩
  rw [primeWindowMass_eq_theta_sub_theta]
  linarith [theta_upper (X := 3*X) (by linarith), theta_nonneg (2*X)]

private noncomputable def indexBound (X : ℝ) : ℕ :=
  if he : ∃ m : ℕ, 1 ≤ m ∧ (Nat.factorial m : ℝ) ≤ X ∧ 3*X < Nat.factorial (m+1) then
    Nat.find he
  else 0

private theorem sparse : (fun X => (indexBound X : ℝ)) =o[atTop] Real.log := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (factorial_isLittleO_log_factorial.bound hc)
  filter_upwards [eventually_ge_atTop (Nat.factorial N : ℝ)] with X hx
  unfold indexBound
  split
  next he =>
    obtain ⟨hm, hf, hg⟩ := Nat.find_spec he
    have hj : N ≤ Nat.find he := by
      by_contra! h
      have hle : (Nat.factorial (Nat.find he + 1) : ℝ) ≤ Nat.factorial N :=
        Nat.cast_le.mpr (Nat.factorial_le h)
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.factorial N)]
    have hp : (1 : ℝ) ≤ Nat.factorial (Nat.find he) := by
      exact_mod_cast Nat.factorial_pos (Nat.find he)
    refine (hN _ hj).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rw [Real.norm_of_nonneg (Real.log_nonneg hp), Real.norm_of_nonneg (Real.log_nonneg (hp.trans hf))]
    exact Real.log_le_log (by linarith) hf
  next => simp only [Nat.cast_zero, norm_zero]; exact mul_nonneg hc.le (norm_nonneg _)

end Erdos1059.Analytic

open Erdos1059.Analytic Filter
theorem OMA.solution : OMA.R_Erdos1059_erdos_1059_R2.H4 := by
  refine ⟨indexBound, sparse, ?_⟩
  intro T
  obtain ⟨A, hA⟩ := eventually_atTop.mp good_window
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max T A) 60)
  have hT : T < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have ha : A < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have h60 : (60 : ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hf : (m : ℝ) ≤ Nat.factorial m := Nat.cast_le.mpr (Nat.self_le_factorial _)
  obtain ⟨X, hx, hy, hlo, hup⟩ := hA (Nat.factorial m) (ha.le.trans hf)
  have he : ∃ n : ℕ, 1 ≤ n ∧ (Nat.factorial n : ℝ) ≤ X ∧ 3*X < Nat.factorial (n+1) := by
    refine ⟨m, ?_, hx, ?_⟩
    · exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith
  refine ⟨X, hT.le.trans (hf.trans hx), hlo, hup, ?_⟩
  unfold indexBound
  rw [dif_pos he]
  exact Nat.find_spec he
