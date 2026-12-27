import OMAStatements.S_mo_408934
import Mathlib

/-! Work with symbols valued in any space `F`: `P m b` says that `b` is smooth and `‖D^k b‖ ≤ C_k (1 + ‖x‖) ^ (m - k)` for all `k`, and
`T φ b` is the convolution with the Schwartz function `φ`. Then `P m b` implies `P (m - 1) (fderiv b)` (theorem `I`), and
`fderiv (T φ b) = T φ (fderiv b)` (theorem `D`, differentiation under the integral, dominated through theorem `B`).
Theorem `M` is an induction on `k` for all `F` at once, since `‖D^(k+1) (T φ b)‖ = ‖D^k (T φ (fderiv b))‖`. Hence the integral
never has to be commuted with multilinear currying, as in the previous proof. The weight estimate is Peetre's inequality
(theorem `p`), as before. -/

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] {m : ℝ} {b : E n → F} (φ : SchwartzMap (E n) ℂ)

def P (m : ℝ) (b : E n → F) := ContDiff ℝ ∞ b ∧ ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ C * (1 + ‖x‖) ^ (m - k)

def T (b : E n → F) (x : E n) := ∫ y, φ y • b (x - y)

theorem p (x y : E n) (s : ℝ) : (1 + ‖x - y‖) ^ s ≤ (1 + ‖x‖) ^ s * (1 + ‖y‖) ^ |s| := by
  obtain h | h := le_total 0 s
  · rw [abs_of_nonneg h, ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    nlinarith [norm_sub_le x y, norm_nonneg x, norm_nonneg y]
  · rw [abs_of_nonpos h, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ h
    nlinarith [norm_sub_norm_le x y, norm_nonneg (x - y), norm_nonneg y]

theorem B (h : P m b) : ∃ g : E n → ℝ, Integrable g ∧ ∀ x y, ‖φ y • b (x - y)‖ ≤ (1 + ‖x‖) ^ m * g y := by
  obtain ⟨C, h⟩ := h.2 0
  simp at h
  obtain ⟨N, k⟩ := exists_nat_ge |m|
  refine ⟨fun y => 2 ^ (N - 1) * C * (‖φ y‖ + ‖y‖ ^ N * ‖φ y‖), (φ.integrable.norm.add (φ.integrable_pow_mul volume N)).const_mul _, fun x y => ?_⟩
  have c : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  calc _ ≤ ‖φ y‖ * (C * ((1 + ‖x‖) ^ m * (2 ^ (N - 1) * (1 + ‖y‖ ^ N)))) := by
        rw [norm_smul]
        gcongr
        refine (h _).trans ?_
        gcongr
        refine (p x y m).trans ?_
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by simp) k).trans (by simpa using add_pow_le zero_le_one (norm_nonneg y) N)
    _ = _ := by ring

theorem I (h : P m b) : P (m - 1) (fderiv ℝ b) := by
  refine ⟨(contDiff_infty_iff_fderiv.1 h.1).2, fun k => (h.2 (k + 1)).imp fun C l x => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  convert l x using 3
  grind

theorem D (h : P m b) (x : E n) : HasFDerivAt (T φ b) (T φ (fderiv ℝ b) x) x := by
  obtain ⟨g, g1, g2⟩ := B φ h
  obtain ⟨f, f1, f2⟩ := B φ (I h)
  have := h.1.continuous
  have := (I h).1.continuous
  have := φ.continuous
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun x y => φ y • fderiv ℝ b (x - y)) (s := {z | (1 + ‖z‖) ^ (m - 1) < (1 + ‖x‖) ^ (m - 1) + 1}) ?_ (.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop)) ((g1.const_mul _).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall (g2 x))) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun y z hz => (f2 z y).trans (mul_le_mul_of_nonneg_right hz.le ((mul_nonneg_iff_of_pos_left (by positivity)).1 ((norm_nonneg _).trans (f2 z y))))) (f1.const_mul _) (.of_forall fun y z _ => ((hasFDerivAt_comp_sub y).2 (h.1.differentiable (by simp) _).hasFDerivAt).const_smul _)
  have : Continuous fun z : E n => (1 + ‖z‖) ^ (m - 1) := (by fun_prop : Continuous fun z : E n => 1 + ‖z‖).rpow_const fun z => .inl (by positivity)
  exact (this.tendsto x).eventually (gt_mem_nhds (lt_add_one _))

theorem M (k : ℕ) (h : P m b) :
    ContDiff ℝ k (T φ b) ∧ ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (T φ b) x‖ ≤ C * (1 + ‖x‖) ^ (m - k) := by
  induction k generalizing F m with
  | zero =>
    obtain ⟨g, g1, g2⟩ := B φ h
    refine ⟨contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (D φ h x).continuousAt), ∫ y, g y, fun x => ?_⟩
    simpa [T, mul_comm, integral_mul_const] using norm_integral_le_of_norm_le (g1.const_mul _) (.of_forall (g2 x))
  | succ k j =>
    have e : fderiv ℝ (T φ b) = T φ (fderiv ℝ b) := funext fun x => (D φ h x).fderiv
    obtain ⟨u, C, v⟩ := j (I h)
    refine ⟨mod_cast contDiff_succ_iff_fderiv.2 ⟨fun x => (D φ h x).differentiableAt, by simp, e ▸ u⟩, C, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, e]
    convert v x using 3
    grind

theorem OMA.solution : type_of% @OMA.S_mo_408934.main := fun n m φ a h => by
  rw [show (fun x => ∫ y, a (x - y) * φ y) = T φ a by ext; simp [T, mul_comm]]
  exact ⟨contDiff_infty.2 fun k => (M φ k h).1, fun k => (M φ k h).2⟩
