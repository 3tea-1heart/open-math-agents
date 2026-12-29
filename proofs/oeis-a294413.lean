import OMAStatements.S_oeis_a294413
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.GoldenRatio

open OMA.S_oeis_a294413 Filter Real

-- If b were to skip two successive values, they would be consecutive
-- terms of a. Keeping the gap bound for all earlier indices rules this out.
theorem OMA.solution : type_of% @OMA.S_oeis_a294413.main := by
  intro a b h
  have H (n : ℕ) : (∀ i ≤ n, a i + 2 ≤ a (i+1)) ∧
      3*n ≤ a n ∧ 3*(n+1) ≤ a (n+1) ∧ b (n+1) ≤ 2*n+4 := by
    induction n with
    | zero =>
      refine ⟨fun i hi => by simp [Nat.eq_zero_of_le_zero hi,h.a_zero,h.a_one],
        by omega,by rw [h.a_one],by rw [h.b_one]⟩
    | succ n ih =>
      obtain ⟨gap,u,v,w⟩ := ih
      have e := h.recurrence n
      have t : a (n+1)+3 ≤ a (n+2) := by
        have := h.a_zero
        have := h.b_one
        cases n <;> omega
      have g (i) (hi : i ≤ n+1) : a i+2 ≤ a (i+1) := by
        rcases eq_or_lt_of_le hi with rfl|l
        · change a (n+1)+2 ≤ a (n+2);omega
        exact gap i (by omega)
      refine ⟨g,v,?_,?_⟩
      · change 3*(n+2) ≤ a (n+2);omega
      change b (n+2) ≤ 2*(n+1)+4
      by_contra! big
      have skip (m) (hm : b (n+1) < m) (lm : m < b (n+2)) : ∃ i,a i=m := by
        refine (h.cover m (by omega)).resolve_right ?_
        rintro ⟨j,rfl⟩
        have := h.strict_b.lt_iff_lt.mp hm
        have := h.strict_b.lt_iff_lt.mp lm
        omega
      obtain ⟨i,hi⟩ := skip (b (n+1)+1) (by omega) (by omega)
      obtain ⟨j,hj⟩ := skip (b (n+1)+2) (by omega) (by omega)
      have hl := h.strict_a.lt_iff_lt.mp (show a i < a (n+2) by omega)
      have := g i (by omega)
      have := h.strict_a.monotone (show i+1 ≤ j from h.strict_a.lt_iff_lt.mp (by omega))
      omega
  have hphi : |1-goldenRatio| ≤ 2/3 := by
    rw [abs_le]
    constructor <;> nlinarith [goldenRatio_sq,one_lt_goldenRatio]
  have est (n : ℕ) : ((n+1:ℝ)^2 ≤ 4*a n) ∧ ((n+2:ℝ)^2 ≤ 4*a (n+1)) ∧
      |(a (n+1):ℝ)-goldenRatio*a n| ≤ 6*n+18 := by
    induction n with
    | zero =>
      rw [h.a_zero,h.a_one,abs_le]
      norm_num
      constructor <;> linarith [abs_le.mp hphi]
    | succ n ih =>
      obtain ⟨_,u,_,v⟩ := H n
      have ha : 3*(n:ℝ) ≤ a n := by exact_mod_cast u
      have hb : (b (n+1):ℝ) ≤ 2*n+4 := by exact_mod_cast v
      have e : (a (n+2):ℝ) = a (n+1)+a n-b (n+1)+6 := by exact_mod_cast h.recurrence n
      push_cast
      refine ⟨by linarith [ih.2.1],by nlinarith [ih.2.1],?_⟩
      have t := (abs_mul _ _).le.trans (mul_le_mul hphi ih.2.2 (abs_nonneg _) (by norm_num))
      rw [show (a (n+2):ℝ)-goldenRatio*a (n+1) =
        (1-goldenRatio)*((a (n+1):ℝ)-goldenRatio*a n)+(6-b (n+1)) by rw [e];nlinarith [goldenRatio_sq],abs_le]
      constructor <;> linarith [abs_le.mp t,Nat.cast_nonneg (α:=ℝ) (b (n+1))]
  change Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (nhds goldenRatio)
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat 72).comp (tendsto_add_atTop_nat 1)))
  have ha_pos : (0 : ℝ) < a n := by nlinarith [(est n).1, Nat.cast_nonneg (α := ℝ) n]
  rw [Real.norm_eq_abs,
    show (a (n + 1) : ℝ) / a n - goldenRatio = ((a (n + 1) : ℝ) - goldenRatio * a n) / a n by
      field_simp,
    abs_div, abs_of_pos ha_pos]
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  rw [div_le_div_iff₀ ha_pos (by positivity)]
  nlinarith [(est n).1, (est n).2.2, Nat.cast_nonneg (α := ℝ) n]
