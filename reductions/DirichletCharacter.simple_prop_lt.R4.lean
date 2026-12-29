import FormalConjectures.Paper.RiemannZetaZeros
import Mathlib

/-! 从三个点的核估计与带余项的零点计数不等式推出严格改进。 -/
namespace OMA.R_DirichletCharacter_simple_prop_lt_R4

open ZetaZeros Filter Real

def H1 : Prop :=
  let a := (√2)⁻¹
  let K (x : ℝ) := (sinc (π*x-a) + sinc (π*x+a)) / (2*sinc a)
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  ∀ (p : ℕ) (c : ℝ), 0 < p → 0 < c → c ≤ 1 →
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      c ≤ (x+y)/p + K x ^ 2 + K y ^ 2 + 2 * K (x+y) ^ 2) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (2 - montgomeryTaylorConst⁻¹ - 4 / ((p:ℝ)*3) - ε) *
        N χ.LFunction T (2*T) ≤ (1 - c/3) * Ns χ.LFunction T (2*T)

def H2 : Prop :=
  let a := (√2)⁻¹
  let K (x : ℝ) := (sinc (π*x-a) + sinc (π*x+a)) / (2*sinc a)
  ∃ p : ℕ, 10 ≤ (p : ℝ) ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      10 / (p:ℝ) ≤ (x+y)/p + K x ^ 2 + K y ^ 2 + 2 * K (x+y) ^ 2

private lemma threshold : (1/2 : ℝ) < 2 - montgomeryTaylorConst⁻¹ := by
  have h : 0 < √2 := by positivity
  have h' : (√2)⁻¹ < π / 2 := by
    linarith [inv_le_one_of_one_le₀ Real.one_lt_sqrt_two.le, Real.pi_gt_three]
  have ht := Real.lt_tan (inv_pos.mpr h) h'
  have hp := lt_trans (inv_pos.mpr h) ht
  unfold montgomeryTaylorConst
  simp only [one_div, inv_div]
  have h₁ : 1 < √2 * tan (√2)⁻¹ := by rw [mul_comm]; exact (inv_lt_iff_one_lt_mul₀ h).mp ht
  have h₂ : √2 * tan (√2)⁻¹ = 2 * (tan (√2)⁻¹ / √2) := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [lt_sub_comm, div_lt_iff₀ (mul_pos h hp)]
  linarith

theorem main : H1 → H2 → type_of% @DirichletCharacter.simple_prop_lt := by
  intro h1 h2 M _ χ hχ
  obtain ⟨p, hp, hK⟩ := h2
  have hp' : (0 : ℝ) < p := by linarith
  let b := 2 - montgomeryTaylorConst⁻¹
  let d := 1 - 10 / (p:ℝ) / 3
  have hd : 0 < d := by
    have : 10 / (p:ℝ) ≤ 1 := (div_le_one hp').mpr hp
    unfold d
    linarith
  let ε := 1 / (3 * (p:ℝ))
  have he : 0 < ε := by unfold ε; positivity
  have hb : b < (b - 4 / ((p:ℝ)*3) - ε) / d := by
    rw [lt_div_iff₀ hd]
    unfold d ε
    field_simp
    unfold b
    linarith [threshold]
  have hevt := h1 M χ hχ p (10 / p) (by exact_mod_cast hp') (by positivity)
    ((div_le_one hp').mpr hp) hK ε he
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 hevt
  let c := (b - 4 / ((p:ℝ)*3) - ε) / d
  refine ⟨c, hb, fun T => if T₀ ≤ T then 0 else c, ?_, ?_⟩
  · apply (Asymptotics.isLittleO_one_iff ℝ).2
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop T₀] with T hT
    simp [hT]
  · intro T _
    by_cases hT : T₀ ≤ T
    · simp only [if_pos hT, sub_zero]
      unfold c
      rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm _ d]
      exact hT₀ T hT
    · simp [hT]

end OMA.R_DirichletCharacter_simple_prop_lt_R4
