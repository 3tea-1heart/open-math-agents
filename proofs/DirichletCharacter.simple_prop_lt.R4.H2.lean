import OMAReductions.R_DirichletCharacter_simple_prop_lt_R4
import Mathlib

/-! 用加法公式排除三个核值同时为零，再在紧集上取最小值。 -/
open Real

namespace ThreePointGap

private lemma mul_sinc_eq (t : ℝ) : t * sinc t = sin t := by
  by_cases ht : t = 0
  · simp [ht]
  rw [sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]

private lemma root_eq {a x : ℝ} (ha : 0 < a) (hs : 0 < sin a) (hc : 0 < cos a)
    (hz : (sinc (x-a) + sinc (x+a)) / (2*sinc a) = 0) :
    cos x = x * sin x / (a * sin a / cos a) := by
  have hp : 0 < sinc a := by
    rw [sinc_of_ne_zero ha.ne']
    exact div_pos hs ha
  have hh := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  have he : (x+a) * sin (x-a) + (x-a) * sin (x+a) = 0 := by
    rw [← mul_sinc_eq, ← mul_sinc_eq (x+a)]
    linear_combination (x-a)*(x+a)*hh
  rw [sin_sub, sin_add] at he
  field_simp
  linarith

private lemma no_triple (x y d : ℝ) (hd : 0 < d)
    (hx : cos x = x * sin x / d) (hy : cos y = y * sin y / d)
    (hz : cos (x+y) = (x+y) * sin (x+y) / d) : False := by
  have nz (t : ℝ) (ht : cos t = t * sin t / d) : sin t ≠ 0 := by
    intro h
    have := sin_sq_add_cos_sq t
    simp [ht,h] at this
  have hn : 0 < x^2 + x*y + y^2 + d^2 := by
    nlinarith [sq_nonneg (x+y), sq_pos_of_pos hd]
  have hh := mul_ne_zero (mul_ne_zero (nz x hx) (nz y hy)) hn.ne'
  apply hh
  rw [cos_add, sin_add, hx, hy] at hz
  field_simp at hz
  linarith

theorem uniform_bound (K : ℝ → ℝ) (hK : Continuous K)
    (hne : ∀ x y : ℝ, K x = 0 → K y = 0 → K (x+y) = 0 → False) :
    ∃ p : ℕ, 10 ≤ (p : ℝ) ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      10 / (p:ℝ) ≤ (x+y)/p + K x ^ 2 + K y ^ 2 + 2 * K (x+y) ^ 2 := by
  let F : ℝ × ℝ → ℝ := fun z => K z.1 ^ 2 + K z.2 ^ 2 + 2 * K (z.1 + z.2) ^ 2
  have hF : Continuous F := by unfold F; fun_prop
  let S := Set.Icc (0 : ℝ) 10
  have hs : S.Nonempty := ⟨0,le_rfl,by norm_num⟩
  obtain ⟨⟨u,v⟩, _, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (hs.prod hs) hF.continuousOn
  have hpos : 0 < F (u,v) := by
    change 0 < K u ^ 2 + K v ^ 2 + 2 * K (u + v) ^ 2
    by_cases hu : K u = 0
    · by_cases hv : K v = 0
      · have hw : K (u+v) ≠ 0 := hne u v hu hv
        positivity
      · positivity
    · positivity
  obtain ⟨p,hp⟩ := exists_nat_gt (max 10 (10 / F (u,v)))
  obtain ⟨hp₁,hp₂⟩ := max_lt_iff.mp hp
  have hp₀ : 0 < (p:ℝ) := by linarith
  refine ⟨p,hp₁.le,?_⟩
  intro x y hx hy
  by_cases h : x+y ≤ 10
  · have hm : F (u,v) ≤ F (x,y) :=
      hmin (show (x,y) ∈ S ×ˢ S from ⟨⟨hx,by dsimp; linarith⟩,⟨hy,by dsimp; linarith⟩⟩)
    have hb : 10 / (p:ℝ) ≤ F (u,v) := by
      rw [div_le_iff₀ hp₀, mul_comm]
      exact ((div_lt_iff₀ hpos).mp hp₂).le
    refine (hb.trans hm).trans ?_
    dsimp [F]
    linarith [div_nonneg (add_nonneg hx hy) hp₀.le]
  · have hh := div_le_div_of_nonneg_right (le_of_not_ge h) hp₀.le
    linarith [sq_nonneg (K x), sq_nonneg (K y), sq_nonneg (K (x+y))]

end ThreePointGap

open ThreePointGap

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_lt_R4.H2 := by
  let a := (√2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hpi : a < π / 2 := by
    unfold a
    linarith [inv_le_one_of_one_le₀ Real.one_lt_sqrt_two.le, Real.pi_gt_three]
  have hc := cos_pos_of_mem_Ioo (show a ∈ Set.Ioo (-(π / 2)) (π / 2) from ⟨by linarith, hpi⟩)
  have hs := sin_pos_of_pos_of_lt_pi ha (by linarith)
  apply uniform_bound (fun x => (sinc (π*x-a) + sinc (π*x+a)) / (2*sinc a))
  · fun_prop
  intro x y hx hy hz
  rw [mul_add] at hz
  exact no_triple (π*x) (π*y) _ (div_pos (mul_pos ha hs) hc)
    (root_eq ha hs hc hx) (root_eq ha hs hc hy) (root_eq ha hs hc hz)
