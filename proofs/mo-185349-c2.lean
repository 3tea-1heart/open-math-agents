import OMAStatements.S_mo_185349_c2

namespace OMA.P_mo_185349_c2

open MvPolynomial OMA.S_mo_185349_c2

noncomputable def F0 : MvPolynomial (Fin 3) ℚ :=
  (X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 - X 2 ^ 2) * (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) + X 2 ^ 4

lemma hom : F0.IsHomogeneous 4 := by
  have hx : ∀ i : Fin 3, (X i ^ 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 := fun i => by
    simpa using (isHomogeneous_X ℚ i).pow 2
  have hxy : (X 0 * X 1 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 :=
    (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)
  have h4 : (X 2 ^ 4 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 4 := by
    simpa using (isHomogeneous_X ℚ (2 : Fin 3)).pow 4
  exact ((((hx 0).add hxy).sub (hx 1)).sub (hx 2)).mul (((hx 0).add hxy).add (hx 1)) |>.add h4

def f (a b c : ℤ) : ℤ := (a ^ 2 + a * b - b ^ 2 - c ^ 2) * (a ^ 2 + a * b + b ^ 2) + c ^ 4

lemma mod2 : ∀ a b c : ZMod 2,
    (a ^ 2 + a * b - b ^ 2 - c ^ 2) * (a ^ 2 + a * b + b ^ 2) + c ^ 4 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 := by decide

lemma even_of (a b c : ℤ) (h : f a b c = 0) : (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b ∧ (2 : ℤ) ∣ c := by
  have h1 : ((f a b c : ℤ) : ZMod 2) = 0 := by rw [h]; simp
  simp only [f] at h1
  push_cast at h1
  obtain ⟨ha, hb, hc⟩ := mod2 _ _ _ h1
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).1 ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).1 hb,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).1 hc⟩

lemma int_zero : ∀ (n : ℕ) (a b c : ℤ), a.natAbs + b.natAbs + c.natAbs ≤ n → f a b c = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 := by
  intro n
  induction n with
  | zero => intro a b c h _; omega
  | succ n ih =>
    intro a b c h hf
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := even_of a b c hf
    have hf' : f a' b' c' = 0 := by
      have : f (2 * a') (2 * b') (2 * c') = 16 * f a' b' c' := by simp only [f]; ring
      omega
    by_cases h0 : a' = 0 ∧ b' = 0 ∧ c' = 0
    · omega
    · exact absurd (ih a' b' c' (by omega) hf') h0

lemma norat (v : Fin 3 → ℚ) (h : eval v F0 = 0) : v = 0 := by
  simp only [F0, map_add, map_sub, map_mul, map_pow, eval_X] at h
  have e : ∀ i, v i = (v i).num / (v i).den := fun i => (Rat.num_div_den (v i)).symm
  have d : ∀ i, ((v i).den : ℚ) ≠ 0 := fun i => by exact_mod_cast (v i).den_nz
  have key : f ((v 0).num * (v 1).den * (v 2).den) ((v 1).num * (v 0).den * (v 2).den)
      ((v 2).num * (v 0).den * (v 1).den) = 0 := by
    have n : ∀ i, ((v i).num : ℚ) = v i * (v i).den := fun i => (Rat.mul_den_eq_num (v i)).symm
    have : ((f ((v 0).num * (v 1).den * (v 2).den) ((v 1).num * (v 0).den * (v 2).den)
      ((v 2).num * (v 0).den * (v 1).den) : ℤ) : ℚ) = 0 := by
      simp only [f]
      push_cast
      rw [n 0, n 1, n 2]
      linear_combination (((v 0).den : ℚ) * (v 1).den * (v 2).den) ^ 4 * h
    exact_mod_cast this
  obtain ⟨h0, h1, h2⟩ := int_zero _ _ _ _ le_rfl key
  have dz : ∀ i, ((v i).den : ℤ) ≠ 0 := fun i => by exact_mod_cast (v i).den_nz
  have z0 : (v 0).num = 0 := by simpa [dz] using h0
  have z1 : (v 1).num = 0 := by simpa [dz] using h1
  have z2 : (v 2).num = 0 := by simpa [dz] using h2
  funext i
  fin_cases i
  · exact Rat.num_eq_zero.1 z0
  · exact Rat.num_eq_zero.1 z1
  · exact Rat.num_eq_zero.1 z2

lemma alg (x y z : ℂ)
    (hx : (2 * x + y) * ((x^2+x*y+y^2) + (x^2+x*y-y^2) - z^2) = 0)
    (hy : (x - 2*y) * (x^2+x*y+y^2) + (x+2*y) * ((x^2+x*y-y^2) - z^2) = 0)
    (hz : 2 * z * (2 * z^2 - (x^2+x*y+y^2)) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have p3 : ∀ t : ℂ, t ^ 3 = 0 → t = 0 := fun t h => by simpa using h
  rcases mul_eq_zero.1 hz with h | h
  · have z0 : z = 0 := by simpa using h
    subst z0
    rcases mul_eq_zero.1 hx with h1 | h1
    · have hyx : y = -2 * x := by linear_combination h1
      subst hyx
      have : x = 0 := p3 x (by linear_combination (1/30) * hy)
      subst this; simp
    · have h2 : x * (x + y) = 0 := by linear_combination (1/2) * h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · subst h3
        have : y = 0 := p3 y (by linear_combination (-1/4) * hy)
        subst this; simp
      · have hxy : x = -y := by linear_combination h3
        subst hxy
        have : y = 0 := p3 y (by linear_combination (-1/4) * hy)
        subst this; simp
  · rcases mul_eq_zero.1 hx with h1 | h1
    · have hyx : y = -2 * x := by linear_combination h1
      subst hyx
      have hzz : z ^ 2 = 3 / 2 * x ^ 2 := by linear_combination (1/2) * h
      have : x = 0 := p3 x (by
        rw [hzz] at hy
        linear_combination (2/69) * hy)
      subst this
      have : z = 0 := by simpa using hzz
      subst this; simp
    · -- M = 2 z^2, A = - z^2
      have hM : x^2+x*y+y^2 = 2 * z^2 := by linear_combination -h
      have hA : x^2+x*y-y^2 = - z^2 := by linear_combination h1 + h
      rw [hM, hA] at hy
      have h3 : y * z ^ 2 = 0 := by linear_combination (-1/8) * hy
      have hz0 : z = 0 := by
        rcases mul_eq_zero.1 h3 with h4 | h4
        · subst h4
          have : z ^ 2 = 0 := by linear_combination (1/3) * (hA - hM)
          simpa using this
        · simpa using h4
      subst hz0
      have hy2 : y ^ 2 = 0 := by linear_combination (1/2) * (hM - hA)
      have hy0 : y = 0 := by simpa using hy2
      subst hy0
      have hx0 : x = 0 := by simpa using hM
      subst hx0; simp

lemma smooth : IsSmoothPlaneCurve F0 := by
  intro v hv _
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  simp [F0, pderiv_X] at h0 h1 h2
  apply hv
  obtain ⟨a, b, c⟩ := alg (v 0) (v 1) (v 2) (by linear_combination h0) (by linear_combination h1)
    (by linear_combination h2)
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

lemma pts : ∀ n : ℕ, ∃ x y : ℤ, (n : ℤ) + 1 ≤ x ∧ (n : ℤ) + 1 ≤ y ∧ x ^ 2 + x * y - y ^ 2 = 1 := by
  intro n
  induction n with
  | zero => exact ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨x, y, hx, hy, h⟩ := ih
    exact ⟨x + y, x + 2 * y, by push_cast; omega, by push_cast; omega, by linear_combination h⟩

end OMA.P_mo_185349_c2

open MvPolynomial OMA.S_mo_185349_c2 OMA.P_mo_185349_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349_c2.main) := by
  intro hmain
  obtain ⟨g, hg, c, hc, hb⟩ := hmain 4 F0 le_rfl hom smooth norat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hg (2 / c))
  obtain ⟨x, y, hx, hy, h⟩ := pts N
  have h1 := hb ![x, y, 1]
  have h2 := hN (H ![x, y, 1]) (by
    simp only [H, Matrix.cons_val_zero]
    refine le_trans ?_ (le_max_left _ _)
    omega)
  have h3 : eval (fun i => ((![x, y, 1] i : ℤ) : ℚ)) F0 = 1 := by
    have hq : (x : ℚ) ^ 2 + x * y - y ^ 2 = 1 := by exact_mod_cast h
    simp only [F0, map_add, map_sub, map_mul, map_pow, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_one]
    linear_combination ((x : ℚ) ^ 2 + x * y + y ^ 2) * hq
  rw [h3] at h1
  rw [div_le_iff₀ hc] at h2
  norm_num at h1
  linarith
