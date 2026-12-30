import OMAStatements.S_mo_421569
import Mathlib

/-! Same plan as the previous proof (local moment bound, exponential envelope of the maximum), with shorter steps.
`Z` transfers integrability and an integral bound from a dominating function. `h`: for `|b| ≤ R`, `|e^u - 1 - u| ≤ u² e^|u|`
(the complex Taylor remainder bound in Mathlib) and `x² ≤ 4 / R² * e^(R|x|)` give `E e^(b X_i) ≤ exp (K b²)`. Stating bounds as
`mgf ∈ Ioc 0 _` carries integrability along, because `0 < mgf` is equivalent to it (`mgf_pos_iff`); `g` multiplies them by independence.
With `c = logCount J / r + K r`, each `y = |S_j|` satisfies `y² ≤ 2 c² + 4 / r² * e^(r (y - c))`, and `e^(r y)` is at most the sum over `j`
of `e^(r S_j) + e^(-r S_j)`, whose mean is at most `e^(r c)`. The second claim is the first one at `r = √(logCount J)`. -/

open MeasureTheory ProbabilityTheory OMA.S_mo_421569 Real Finset
theorem OMA.solution : type_of% @OMA.S_mo_421569.main := by
  intro Ω I J _ _ _ _ μ _ X a R L A m B p _ C D
  unfold maxAbs momentConstant
  let S := sumFamily X a
  have Z {f G : Ω → ℝ} {B} (h : ∀ ω, |f ω| ≤ G ω) (w : ∫ ω, G ω ∂μ ≤ B) (u : Measurable f := by fun_prop) (v : Integrable G μ := by fun_prop) : Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ B :=
    have i := v.mono' (by fun_prop) (.of_forall h)
    ⟨i, (integral_mono i v fun ω ↦ (abs_le.1 (h ω)).2).trans w⟩
  have h i b (q : |b| ≤ R) : mgf (X i) μ b ∈ Set.Ioc 0 (exp (4 * L / R ^ 2 * b ^ 2)) := by
    have ⟨u, v⟩ := B i
    have ⟨w, y⟩ := C i
    refine (Z (G := fun ω ↦ 1 + b * X i ω + b ^ 2 * (4 / R ^ 2 * exp (2 * R * |X i ω|))) (fun ω ↦ ?_) (.trans ?_ (add_one_le_exp _))).imp_left mgf_pos_iff.2
    · have U := Complex.norm_exp_sub_sum_le_norm_mul_exp ↑(b * X i ω) 2
      simp [sum_range_succ] at U
      norm_cast at U
      have : |X i ω| ^ 2 ≤ 4 / R ^ 2 * exp (R * |X i ω|) := by
        field_simp
        nlinarith [pow_div_factorial_le_exp (|X i ω| * R) (by positivity) 2]
      grw [mul_pow, this] at U
      nth_grw 2 [q] at U
      rw [abs_exp, mul_assoc, two_mul, exp_add, ← sq_abs]
      linarith [abs_le.1 U]
    simp (disch := fun_prop) [integral_add, integral_const_mul, v]
    grw [y]
    grind
  refine (and_iff_left_of_imp fun k h ↦ ?_).2 fun r l s ↦ ?_
  · have l : 0 < logCount J := log_pos (by norm_cast; grind [@Fintype.card_pos J _ _])
    refine (k _ (sqrt_pos.2 l) h).2.trans_eq ?_
    field_simp
    grind [sq_sqrt l.le]
  have g t (_ : t = r ∨ t = -r) j : mgf (S j) μ t ∈ Set.Ioc 0 (exp (4 * L / R ^ 2 * t ^ 2)) := by
    simp only [S, mgf, mul_sum, exp_sum, ← mul_assoc]
    rw [A.integral_fun_prod_comp (f := fun i x ↦ exp (t * a j i * x)) (by fun_prop) (by fun_prop)]
    choose p q using fun i ↦ h i (t * a j i) (by grind [abs_mul])
    refine ⟨prod_pos fun i _ ↦ p i, (prod_le_prod (fun i _ ↦ (p i).le) fun i _ ↦ q i).trans_eq ?_⟩
    simp [← exp_sum, ← mul_sum, mul_pow, D]
  choose u v using g r (.inl rfl)
  choose w y using g (-r) (.inr rfl)
  simp only [mgf_pos_iff] at u w
  generalize e : logCount J / r + 4 * L / R ^ 2 * r = c
  refine Z (G := fun ω ↦ 2 * c ^ 2 + 4 / r ^ 2 * ((∑ j, (exp (r * S j ω) + exp (-r * S j ω))) / exp (r * c))) (fun ω ↦ ?_) ?_
  · rw [abs_sq]
    refine sup'_induction (p := (· ^ 2 ≤ _)) _ _ (by grind) fun j _ ↦ ?_
    grw [← single_le_sum (fun _ _ ↦ by positivity) (mem_univ j), neg_mul, ← exp_abs_le, abs_mul, abs_of_pos l, ← exp_sub, ← mul_sub]
    field_simp
    by_cases k : 0 ≤ r * (|S j ω| - c)
    · nlinarith [quadratic_le_exp_of_nonneg k, sq_nonneg (r * (|S j ω| - 2 * c))]
    · nlinarith [exp_pos (r * (|S j ω| - c)), (by positivity : 0 ≤ r * |S j ω|)]
  simp (disch := fun_prop) only [integral_add, integral_const_mul, integral_finset_sum, integral_div, ← mgf.eq_1]
  grw [sum_le_sum fun j _ ↦ add_le_add (v j) (y j)]
  rw [← e, mul_add, mul_div_cancel₀ _ l.ne', exp_add, logCount, exp_log (by positivity)]
  simp
  field_simp
  grind
