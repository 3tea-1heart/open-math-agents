import OMAStatements.S_mo_425858_c2

namespace OMA.P_mo_425858_c2

/-- `(z, x, y)` is orthogonal to a vector of norm `-1`. -/
def Orth (z x y : ℤ) : Prop :=
  ∃ c p q : ℤ, c * c - p * p - q * q = -1 ∧ c * z - p * x - q * y = 0

lemma orth_abs {z x y : ℤ} (h : Orth |z| |x| |y|) : Orth z x y := by
  obtain ⟨c, p, q, h1, h2⟩ := h
  have key : ∀ a : ℤ, ∃ s : ℤ, s * s = 1 ∧ |a| = s * a := by
    intro a
    rcases abs_choice a with h | h
    · exact ⟨1, by norm_num, by rw [h]; ring⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  obtain ⟨s, hs, hz⟩ := key z
  obtain ⟨t, ht, hx⟩ := key x
  obtain ⟨u, hu, hy⟩ := key y
  rw [hz, hx, hy] at h2
  refine ⟨s * c, t * p, u * q, ?_, ?_⟩
  · linear_combination h1 + c * c * hs - p * p * ht - q * q * hu
  · linear_combination h2

lemma orth_of_reflect {z x y : ℤ}
    (h : Orth (z + 2 * (z - x - y)) (x + 2 * (z - x - y)) (y + 2 * (z - x - y))) :
    Orth z x y := by
  obtain ⟨c, p, q, h1, h2⟩ := h
  refine ⟨c + 2 * (c - p - q), p + 2 * (c - p - q), q + 2 * (c - p - q), ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2

lemma orth_all (n : ℕ) : ∀ z x y : ℤ, z.natAbs ≤ n → z * z - x * x - y * y = 2 →
    Orth z x y := by
  induction n with
  | zero =>
    intro z x y hn h
    have hz : z = 0 := by omega
    subst hz
    nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  | succ n ih =>
    intro z x y hn h
    apply orth_abs
    have hz' : |z| ≤ n + 1 := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hn
    have h' : |z| * |z| - |x| * |x| - |y| * |y| = 2 := by
      simpa only [abs_mul_abs_self] using h
    have hz0 := abs_nonneg z
    have hx0 := abs_nonneg x
    have hy0 := abs_nonneg y
    generalize |z| = a at *
    generalize |x| = b at *
    generalize |y| = c at *
    rcases eq_or_lt_of_le hx0 with hb | hb
    · exact ⟨0, 1, 0, by norm_num, by rw [← hb]; ring⟩
    rcases eq_or_lt_of_le hy0 with hc | hc
    · exact ⟨0, 0, 1, by norm_num, by rw [← hc]; ring⟩
    rcases lt_trichotomy a (b + c) with hlt | heq | hgt
    · apply orth_of_reflect
      apply ih
      · have h1 : a + 2 * (a - b - c) < a := by omega
        have h2 : -a < a + 2 * (a - b - c) := by
          by_contra hcon
          have h3 : 2 * a ≤ b + c := by omega
          nlinarith [mul_self_nonneg (b - c), mul_self_le_mul_self (by omega) h3]
        omega
      · linear_combination h'
    · exact ⟨1, 1, 1, by norm_num, by rw [heq]; ring⟩
    · exfalso
      have h3 : b + c + 1 ≤ a := by omega
      nlinarith [mul_self_le_mul_self (by omega) h3, mul_pos hb hc]

end OMA.P_mo_425858_c2

open OMA.S_mo_425858_c2 OMA.P_mo_425858_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_425858_c2.main := by
  have h1 : ∀ L, inter L L = 4 → ∃ E, inter E E = -2 ∧ inter E L = 0 := by
    rintro ⟨z, x, y⟩ h4
    simp only [inter] at h4
    obtain ⟨c, p, q, h1, h2⟩ := orth_all z.natAbs z x y le_rfl (by linarith)
    refine ⟨(c, p, q), ?_, ?_⟩
    · simp only [inter]
      linarith
    · simp only [inter]
      linarith
  have h0 : ¬ ∃ L, QuarticClass L := by
    rintro ⟨L, -, h4, -, hE⟩
    exact hE (h1 L h4)
  refine ⟨h1, h0, ?_⟩
  ext d
  refine ⟨?_, fun h => h.elim⟩
  rintro ⟨L, hL, -⟩
  exact h0 ⟨L, hL⟩
