import OMAStatements.S_mo_392519
import Mathlib

-- Construction: with S = sqrt (x^2 + 1/(n+1)), t = x2 - S x1, A = (1 + S'^2)^(-1/2) and
-- C = A A' S' / 2, the function A t exp (C t) works; the derivatives on the graph are explicit.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_392519
open OMA.S_mo_392519
open Filter Topology
open scoped ContDiff

theorem solution : type_of% @main := by
  let s (n : ℕ) (x : ℝ) := √(x ^ 2 + 1 / (n + 1))
  let a n x := (√(1 + deriv (s n) x ^ 2))⁻¹
  let c n x := a n x * deriv (a n) x * deriv (s n) x / 2
  let F n (p : ℝ × ℝ) := a n p.1 * (p.2 - s n p.1) * Real.exp (c n p.1 * (p.2 - s n p.1))
  have hs n : ContDiff ℝ ∞ (s n) := by unfold s; fun_prop (disch := intro; positivity)
  have ha n : ContDiff ℝ ∞ (a n) := by unfold a; fun_prop (disch := intro; positivity)
  have hc n : ContDiff ℝ ∞ (c n) := by unfold c; fun_prop
  have hz n p : F n p = 0 ↔ p.2 = s n p.1 := by
    have : 0 < a n p.1 := by unfold a; positivity
    simp [F, this.ne', sub_eq_zero]
  refine ⟨F, fun n => by unfold F; fun_prop, ?_, ?_⟩
  · have hu (g : ℝ → ℝ) : {p : ℝ × ℝ | p.2 = g p.1} = ⋃ x, {(x, g x)} := by ext; simp [Prod.ext_iff, eq_comm]
    refine tendsto_nhds_bot_mono' (f := fun n : ℕ => ENNReal.ofReal √(1 / (n + 1)))
      (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat.sqrt) fun n => ?_
    rw [show F n ⁻¹' {0} = {p | p.2 = s n p.1} from Set.ext (hz n), hu (s n), hu (|·|)]
    refine Metric.hausdorffEDist_iUnion_le.trans (iSup_le fun x => ?_)
    rw [Metric.hausdorffEDist_singleton, edist_le_ofReal (Real.sqrt_nonneg _), Prod.dist_eq]
    refine max_le (by simp) ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity)))),
      sub_le_iff_le_add', Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs x, Real.sq_sqrt (show (0:ℝ) ≤ 1 / (n + 1) by positivity),
      mul_nonneg (abs_nonneg x) (Real.sqrt_nonneg (1 / (n + 1)))]
  · simp only [← forall_and]
    intro n ⟨x, y⟩ hp
    obtain rfl : y = s n x := (hz _ _).1 hp
    have hq x : a n x ^ 2 * (1 + deriv (s n) x ^ 2) = 1 := by
      unfold a; rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
    have h := congrArg (deriv · x) (funext hq)
    obtain ⟨_, h1⟩ := contDiff_infty_iff_deriv.1 (hs n)
    obtain ⟨_, _⟩ := contDiff_infty_iff_deriv.1 h1
    obtain ⟨_, h2⟩ := contDiff_infty_iff_deriv.1 (ha n)
    obtain ⟨_, _⟩ := contDiff_infty_iff_deriv.1 h2
    obtain ⟨_, h3⟩ := contDiff_infty_iff_deriv.1 (hc n)
    obtain ⟨_, _⟩ := contDiff_infty_iff_deriv.1 h3
    simp (disch := fun_prop) [d1, d2, F, deriv_fun_mul, deriv_fun_sub, deriv_fun_add, _root_.deriv_exp] at h ⊢
    simp only [c]
    exact ⟨by linear_combination hq x,
      by linear_combination h / 2 - a n x * deriv (a n) x * deriv (s n) x ^ 2 * hq x,
      by linear_combination a n x * deriv (a n) x * deriv (s n) x * hq x⟩

end OMA.P_mo_392519

theorem OMA.solution : type_of% @OMA.S_mo_392519.main := OMA.P_mo_392519.solution
