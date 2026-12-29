import FormalConjectures.OptimizationConstants.«7b»
import Mathlib
/-!
利用 Prajay Basu 的同步逼近方法。先估计两个复乘格上的 Weierstrass 函数，
用周期性排除原函数，再通过插值行列式和代数数高度得到有理逼近的下界。
本分解选取较大的阶数和次数上限，以便只使用初等 Chebyshev 估计。
-/
namespace OMA.R_Constant7b_c7b_upper_bound_R2

open Filter Complex
open scoped Real NNReal ENNReal

/-- 格点平移公式、扭点取值和 sigma 函数的增长估计。 -/
def H1 : Prop :=
  ∀ (b : Bool) (L : PeriodPair),
      let w : ℝ := if b then Real.Gamma (1/3)^3/(2*π) else Real.Gamma (1/4)^2/(2*√(2*π))
      let v : ℂ := √(3:ℝ)
      L.ω₁ = w → L.ω₂ = (if b then (-1+I*v)/2 else I)*w →
      let u := if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
      let θ := if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
      let S := fun z : ℂ => z * ∏' l : L.lattice,
        (1-z/l)*Complex.exp (z/l+(z/l)^2/2)
      let Z := fun z : ℂ => ∑' l : L.lattice, (1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
      (L.g₂ = (if b then 0 else 4) ∧ L.g₃ = (if b then 1 else 0)) ∧
      (L.weierstrassP u = (if b then 0 else 1) ∧
        (if b then L.derivWeierstrassP u = I ∨ L.derivWeierstrassP u = -I
         else L.derivWeierstrassP u = 0)) ∧
      (∀ m n : ℤ, let z := u+(m*L.ω₁+n*L.ω₂);
                  (Z z-θ*z)/I = -2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w) ∧ 1 < ‖S z‖) ∧
      ∀ z : ℂ, ‖S z‖ ≤ w * Real.exp (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2)

/-- 周期亚纯函数的导数不可能在开圆盘上等于移位后的负 Weierstrass 函数。 -/
def H2 : Prop :=
  ∀ (L : PeriodPair) (α : ℂ) (A B : ℂ → ℂ),
      AnalyticOnNhd ℂ A (L.lattice : Set ℂ)ᶜ → AnalyticOnNhd ℂ B (L.lattice : Set ℂ)ᶜ →
      (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, A (z + ω) = A z) →
      (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, B (z + ω) = B z) →
      ∀ z₀ : ℂ, ∀ R : ℝ, 0 < R →
      (∀ z ∈ Metric.ball z₀ R, z ∉ L.lattice ∧ B z ≠ 0) →
      ¬ ∀ z ∈ Metric.ball z₀ R, HasDerivAt (fun w ↦ A w / B w) (-L.weierstrassP z - α) z

/-- 由解析性质和原函数障碍推出有限次数内的同步逼近下界。 -/
def H3 : Prop :=
  (∀ (b : Bool) (L : PeriodPair),
      let w : ℝ := if b then Real.Gamma (1/3)^3/(2*π) else Real.Gamma (1/4)^2/(2*√(2*π))
      let v : ℂ := √(3:ℝ)
      L.ω₁ = w → L.ω₂ = (if b then (-1+I*v)/2 else I)*w →
      let u := if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
      let θ := if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
      let S := fun z : ℂ => z * ∏' l : L.lattice,
        (1-z/l)*Complex.exp (z/l+(z/l)^2/2)
      let Z := fun z : ℂ => ∑' l : L.lattice, (1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
      (L.g₂ = (if b then 0 else 4) ∧ L.g₃ = (if b then 1 else 0)) ∧
      (L.weierstrassP u = (if b then 0 else 1) ∧
        (if b then L.derivWeierstrassP u = I ∨ L.derivWeierstrassP u = -I
         else L.derivWeierstrassP u = 0)) ∧
      (∀ m n : ℤ, let z := u+(m*L.ω₁+n*L.ω₂);
                  (Z z-θ*z)/I = -2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w) ∧ 1 < ‖S z‖) ∧
      ∀ z : ℂ, ‖S z‖ ≤ w * Real.exp (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2)) →
    (∀ (L : PeriodPair) (α : ℂ) (A B : ℂ → ℂ),
      AnalyticOnNhd ℂ A (L.lattice : Set ℂ)ᶜ → AnalyticOnNhd ℂ B (L.lattice : Set ℂ)ᶜ →
      (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, A (z + ω) = A z) →
      (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, B (z + ω) = B z) →
      ∀ z₀ : ℂ, ∀ R : ℝ, 0 < R →
      (∀ z ∈ Metric.ball z₀ R, z ∉ L.lattice ∧ B z ≠ 0) →
      ¬ ∀ z ∈ Metric.ball z₀ R, HasDerivAt (fun w ↦ A w / B w) (-L.weierstrassP z - α) z) →
    (let y := Real.Gamma (1 / 4)
    let x : ℂ := ↑(Real.sqrt (2*Real.pi) / y)
    ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (a : Fin 2 → F) (d : ℕ) (H : ℝ),
      Module.finrank ℚ F ≤ d → d ≤ 1000000000000 → 1000000 ≤ H →
      Height.logHeight (Option.elim' (1 : F) a) / (Module.finrank ℚ F : ℝ) ≤ H →
      Real.exp (-(65000455000*d*H)) ≤ max ‖(a 0 : ℂ) - x^3*y‖ ‖(a 1 : ℂ) - 2*x^4‖)

/-- 由同步逼近分离估计推出以有理数对数高度表示的逼近下界。 -/
def H4 : Prop :=
  (let y := Real.Gamma (1 / 4)
    let x : ℂ := ↑(Real.sqrt (2*Real.pi) / y)
    ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (a : Fin 2 → F) (d : ℕ) (H : ℝ),
      Module.finrank ℚ F ≤ d → d ≤ 1000000000000 → 1000000 ≤ H →
      Height.logHeight (Option.elim' (1 : F) a) / (Module.finrank ℚ F : ℝ) ≤ H →
      Real.exp (-(65000455000*d*H)) ≤ max ‖(a 0 : ℂ) - x^3*y‖ ‖(a 1 : ℂ) - 2*x^4‖) →
    (∀ (p : ℤ) (q : ℕ), 0 < q →
      let h := Real.log (max |(p:ℝ)| (q:ℝ))
      1000000 ≤ h → Real.exp (-(2665019655000000000000001:ℝ)*h) < |(p:ℝ)/q - Real.Gamma (1/4)|)

theorem main : H1 → H2 → H3 → H4 → type_of% @Constant7b.c7b_upper_bound := by
  intro ell obs simultaneous convertApprox
  have estimate := convertApprox (simultaneous ell obs)
  unfold Constant7b.C7b Constant7a.irrationalityExponent
  apply sSup_le
  rintro _ ⟨p, hp, rfl⟩
  let x := Real.Gamma (1/4)
  change LiouvilleWith (p : ℝ) x at hp
  by_contra! hlt
  have hgt : (10 : ℝ) ^ 143 < (p : ℝ) := by exact_mod_cast hlt
  have freq := hp.frequently_lt_rpow_neg hgt
  obtain ⟨N, hN⟩ := exists_nat_gt (max (Real.exp 1000000) (|x|+1))
  obtain ⟨q, hq, a, _, small⟩ := ((eventually_ge_atTop N).and_frequently freq).exists
  have large := hN.trans_le (Nat.cast_le.mpr hq)
  have qx := (le_max_right _ _).trans_lt large
  have qone : (1:ℝ) < q := by linarith [abs_nonneg x]
  have qpos : (0:ℝ) < q := zero_lt_one.trans qone
  have hl : 1000000 < Real.log (q:ℝ) := by
    rw [← Real.exp_lt_exp, Real.exp_log qpos]
    exact (le_max_left _ _).trans_lt large
  rw [Real.rpow_def_of_pos qpos] at small
  have close : |x-(a:ℝ)/q| < 1 := small.trans (Real.exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg (Real.log_pos qone) (by norm_num)))
  have frac : |(a:ℝ)/q| ≤ q := by
    have t := abs_sub_le ((a:ℝ)/q) x 0
    rw [sub_zero, sub_zero, abs_sub_comm] at t
    linarith
  rw [abs_div, abs_of_pos qpos] at frac
  have hu := Real.log_le_log (qpos.trans_le (le_max_right |(a:ℝ)| _))
    (max_le ((div_le_iff₀ qpos).mp frac) (le_mul_of_one_le_right qpos.le qone.le))
  rw [Real.log_mul qpos.ne' qpos.ne'] at hu
  have low := estimate a q (Nat.cast_pos.mp qpos)
    (hl.le.trans (Real.log_le_log qpos (le_max_right _ _)))
  rw [abs_sub_comm] at low
  have bad := Real.exp_lt_exp.mp (low.trans small)
  linarith only [hu, hl, bad]

end OMA.R_Constant7b_c7b_upper_bound_R2
