import OMAStatements.S_mo_279602_c2

open OMA.S_mo_279602_c2

namespace OMA.P_mo_279602_c2

lemma trig (x : ℝ) : |Real.sin x - x * Real.cos x| ≤ |x| ^ 3 / 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → |Real.sin y - y * Real.cos y| ≤ y ^ 3 / 2 := by
    intro y hy
    have h1 := Real.sin_le hy
    have h2 := Real.one_sub_sq_div_two_le_cos (x := y)
    have h3 := Real.cos_le_one y
    have h4 : y - y ^ 3 / 2 ≤ Real.sin y := by
      have := Real.sin_ge_sub_cube hy
      have h5 : 0 ≤ y ^ 3 := by positivity
      linarith
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact key x h
  · have := key (-x) (by linarith)
    rw [Real.sin_neg, Real.cos_neg] at this
    rw [abs_of_nonpos h, ← abs_neg]
    convert this using 2
    ring

lemma nexp (x : ℝ) : ‖Complex.exp (Complex.I * x)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

lemma step (p : ℝ) :
    ‖(1 - Complex.I * p) - (1 + Complex.I * p) * Complex.exp (-(2 * (Complex.I * p)))‖ ≤ |p| ^ 3 := by
  have h : (1 - Complex.I * p) - (1 + Complex.I * p) * Complex.exp (-(2 * (Complex.I * p)))
      = Complex.exp (Complex.I * ((-p : ℝ) : ℂ)) * (2 * Complex.I * ((Real.sin p - p * Real.cos p : ℝ) : ℂ)) := by
    have e1 : Complex.exp (-(2 * (Complex.I * p))) =
        Complex.exp (Complex.I * ((-p : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-p : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (Complex.I * ((-p : ℝ) : ℂ)) = Complex.cos p - Complex.sin p * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [e1, e2]
    push_cast
    have hs := Complex.sin_sq_add_cos_sq (p : ℂ)
    have hI := Complex.I_sq
    generalize Complex.sin (p : ℂ) = s at *
    generalize Complex.cos (p : ℂ) = c at *
    generalize Complex.I = i at *
    grind
  rw [h, norm_mul, nexp, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have := trig p
  norm_num
  linarith

lemma sumsq (N : ℕ) : ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have hn : (0:ℝ) < n := by exact_mod_cast h
      have : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / n - 1 / (n + 1) := by
        rw [div_sub_div _ _ hn.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith

lemma tele (θ : ℝ) (N : ℕ) :
    ‖(1 + Complex.I * θ) * S θ N
      - (N + 1 + Complex.I * θ / 2) * Complex.exp (Complex.I * θ * ((harmonic N : ℝ) : ℂ))
      + (1 + Complex.I * θ / 2)‖ ≤ |θ| ^ 3 / 8 * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 := by
  induction N with
  | zero => simp [S]
  | succ n ih =>
    have hS : S θ (n + 1) = S θ n + Complex.exp (Complex.I * θ * ((harmonic (n + 1) : ℝ) : ℂ)) := by
      unfold S; rw [Finset.sum_Icc_succ_top (by omega)]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hnc : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn
    set p : ℝ := θ / (2 * (n + 1)) with hp
    have hth : (θ : ℂ) = 2 * (n + 1) * p := by
      rw [hp]; push_cast; field_simp
    have hexp : Complex.exp (Complex.I * θ * ((harmonic n : ℝ) : ℂ)) =
        Complex.exp (Complex.I * θ * ((harmonic (n + 1) : ℝ) : ℂ)) *
          Complex.exp (-(2 * (Complex.I * p))) := by
      rw [← Complex.exp_add, harmonic_succ]
      congr 1
      rw [hp]; push_cast; field_simp; ring
    have hE : ‖Complex.exp (Complex.I * θ * ((harmonic (n + 1) : ℝ) : ℂ))‖ = 1 := by
      have := nexp (θ * (harmonic (n + 1) : ℝ))
      rw [← this]; congr 2; push_cast; ring
    rw [Finset.sum_range_succ, mul_add]
    rw [hexp] at ih
    rw [hS]
    set E := Complex.exp (Complex.I * θ * ((harmonic (n + 1) : ℝ) : ℂ))
    set q := Complex.exp (-(2 * (Complex.I * p))) with hq
    have hst := step p
    rw [← hq] at hst
    have hsplit : (1 + Complex.I * θ) * (S θ n + E)
        - (((n + 1 : ℕ) : ℂ) + 1 + Complex.I * θ / 2) * E + (1 + Complex.I * θ / 2)
        = ((1 + Complex.I * θ) * S θ n - (n + 1 + Complex.I * θ / 2) * (E * q)
            + (1 + Complex.I * θ / 2))
          - E * (((n : ℂ) + 1) * ((1 - Complex.I * p) - (1 + Complex.I * p) * q)) := by
      rw [hth]; push_cast; ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ih ?_)
    rw [norm_mul, hE, one_mul, norm_mul]
    have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h1]
    calc ((n : ℝ) + 1) * _ ≤ ((n : ℝ) + 1) * |p| ^ 3 := by gcongr
      _ = |θ| ^ 3 / 8 * (1 / ((n : ℝ) + 1) ^ 2) := by
        rw [hp, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * (n + 1))]
        field_simp; ring

lemma harm (N : ℕ) (hN : 1 ≤ N) :
    N * |(harmonic N : ℝ) - (Real.log N + Real.eulerMascheroniConstant)| ≤ 1 := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  unfold Real.eulerMascheroniSeq at h1
  unfold Real.eulerMascheroniSeq' at h2
  rw [if_neg (by omega)] at h2
  have h3 : Real.log (N + 1) ≤ Real.log N + 1 / N := by
    have : (N : ℝ) + 1 = N * (1 + 1 / N) := by field_simp
    rw [this, Real.log_mul hp.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + 1 / N)
    linarith
  rw [abs_of_nonneg (by linarith)]
  calc (N : ℝ) * _ ≤ N * (1 / N) := by gcongr; linarith
    _ = 1 := by field_simp

lemma nden (θ : ℝ) : ‖1 + Complex.I * θ‖ = √(1 + θ ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring

lemma expdiff (a b : ℝ) : ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
  have : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)
      = Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [this, norm_mul, nexp, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma mainterm (θ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ‖S θ N - N * Complex.exp (Complex.I * θ *
            ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)) / (1 + Complex.I * θ)‖
          ≤ 3 + θ ^ 2 / 4 := by
  have hr : 0 < √(1 + θ ^ 2) := by positivity
  have hd : (1 + Complex.I * θ) ≠ 0 := by rw [← norm_pos_iff, nden]; exact hr
  have ht := tele θ N
  have hsq := sumsq N
  have hN0 : (0:ℝ) ≤ 1 / N := by positivity
  set A := Complex.exp (Complex.I * θ * ((harmonic N : ℝ) : ℂ)) with hA
  set B := Complex.exp (Complex.I * θ *
            ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)) with hB
  have hA' : A = Complex.exp (Complex.I * ((θ * (harmonic N : ℝ) : ℝ) : ℂ)) := by
    rw [hA]; congr 1; push_cast; ring
  have hB' : B = Complex.exp (Complex.I *
      ((θ * (Real.log N + Real.eulerMascheroniConstant) : ℝ) : ℂ)) := by
    rw [hB]; congr 1; push_cast; ring
  have hAn : ‖A - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hA', nexp]; norm_num
  have hAB : N * ‖A - B‖ ≤ |θ| := by
    have h1 := expdiff (θ * (harmonic N : ℝ)) (θ * (Real.log N + Real.eulerMascheroniConstant))
    rw [← hA', ← hB', ← mul_sub, abs_mul] at h1
    have h2 := harm N hN
    calc (N : ℝ) * ‖A - B‖ ≤ N * (|θ| * |(harmonic N : ℝ) - (Real.log N + Real.eulerMascheroniConstant)|) := by gcongr
      _ = |θ| * (N * |(harmonic N : ℝ) - (Real.log N + Real.eulerMascheroniConstant)|) := by ring
      _ ≤ |θ| * 1 := by gcongr
      _ = |θ| := mul_one _
  have habs : |θ| ≤ √(1 + θ ^ 2) := Real.abs_le_sqrt (by linarith)
  have hhalf : ‖1 + Complex.I * θ / 2‖ ≤ √(1 + θ ^ 2) := by
    have := nden (θ / 2)
    have e : 1 + Complex.I * θ / 2 = 1 + Complex.I * ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, this]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg θ]
  have hid : S θ N - N * B / (1 + Complex.I * θ)
      = (((1 + Complex.I * θ) * S θ N - (N + 1 + Complex.I * θ / 2) * A + (1 + Complex.I * θ / 2))
        + (1 + Complex.I * θ / 2) * (A - 1) + N * (A - B)) / (1 + Complex.I * θ) := by
    field_simp; ring
  rw [hid, norm_div, nden, div_le_iff₀ hr]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have b1 : |θ| ^ 3 / 8 * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 ≤ θ ^ 2 / 4 * √(1 + θ ^ 2) := by
    calc _ ≤ |θ| ^ 3 / 8 * 2 := by gcongr; linarith
      _ = |θ| ^ 2 / 4 * |θ| := by ring
      _ ≤ |θ| ^ 2 / 4 * √(1 + θ ^ 2) := by gcongr
      _ = _ := by rw [sq_abs]
  have b2 : ‖1 + Complex.I * θ / 2‖ * ‖A - 1‖ ≤ √(1 + θ ^ 2) * 2 := by gcongr
  linarith

lemma mainnorm (θ : ℝ) (N : ℕ) : ‖N * Complex.exp (Complex.I * θ *
            ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)) / (1 + Complex.I * θ)‖
    = N / √(1 + θ ^ 2) := by
  have : Complex.I * θ * ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)
      = Complex.I * ((θ * (Real.log N + Real.eulerMascheroniConstant) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, norm_div, norm_mul, nexp, nden, Complex.norm_natCast, mul_one]

end OMA.P_mo_279602_c2

open OMA.P_mo_279602_c2

theorem OMA.solution : type_of% @OMA.S_mo_279602_c2.main := by
  refine ⟨?_, fun θ => ⟨mainterm θ, ?_, ?_⟩⟩
  · intro z hz N
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    unfold S
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.cpow_def_of_ne_zero hz0]
    congr 2
    rw [Complex.log, hz]; simp [mul_comm]
  · intro N hN
    have h1 := mainterm θ N hN
    have h2 := norm_le_norm_add_norm_sub' (S θ N) (N * Complex.exp (Complex.I * θ *
            ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)) / (1 + Complex.I * θ))
    rw [mainnorm] at h2
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun N : ℕ => (3 + θ ^ 2 / 4) / (N : ℝ))
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat _)
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hp : (0:ℝ) < N := by exact_mod_cast hN
    have h1 := mainterm θ N hN
    have h2 := abs_norm_sub_norm_le (S θ N) (N * Complex.exp (Complex.I * θ *
            ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)) / (1 + Complex.I * θ))
    rw [mainnorm] at h2
    have e : ‖S θ N‖ / N - 1 / √(1 + θ ^ 2) = (‖S θ N‖ - N / √(1 + θ ^ 2)) / N := by
      field_simp
    rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hp]
    gcongr
    exact h2.trans h1
