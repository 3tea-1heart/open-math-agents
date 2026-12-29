import OMAStatements.S_mo_331428_c2

namespace OMA.P_mo_331428_c2
open Polynomial OMA.S_mo_331428_c2

/-- Positive resultant: both quadratic factors are diagonalized by one substitution. -/
lemma rep_of_res (P : ℝ[X]) (a p₁ q₁ p₂ q₂ : ℝ)
    (hP : ∀ x, P.eval x = a * (x ^ 2 + p₁ * x + q₁) * (x ^ 2 + p₂ * x + q₂))
    (h : 0 < (q₂ - q₁) ^ 2 - (p₂ - p₁) * (p₁ * q₂ - p₂ * q₁)) : ReducesToEvenForm P := by
  by_cases hA : p₂ - p₁ = 0
  · have hp : p₂ = p₁ := by linarith
    subst hp
    refine ⟨1, -p₂ / 2, 0, a * (q₁ - p₂ ^ 2 / 4), a, q₂ - p₂ ^ 2 / 4, 1, by norm_num, ?_⟩
    intro t _
    rw [hP]
    simp only [zero_mul, zero_add, div_one, one_pow]
    ring
  · set A := p₂ - p₁ with hAd
    set B := q₂ - q₁ with hBd
    set D := B ^ 2 - A * (p₁ * q₂ - p₂ * q₁) with hD
    set w := Real.sqrt D with hw
    have hw2 : w ^ 2 = D := Real.sq_sqrt h.le
    have hw0 : 0 < w := Real.sqrt_pos.2 h
    obtain ⟨r, hr⟩ : ∃ r, r = (-B - w) / A := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = (-B + w) / A := ⟨_, rfl⟩
    have hrA : A * r = -B - w := by rw [hr]; field_simp
    have hsA : A * s = -B + w := by rw [hs]; field_simp
    have hsum : A * (r + s) = -2 * B := by linarith
    have hprod : A * (r * s) = p₁ * q₂ - p₂ * q₁ := by
      apply mul_left_cancel₀ hA
      have : A * (A * (r * s)) = (A * r) * (A * s) := by ring
      rw [this, hrA, hsA]
      linear_combination -hw2 + hD
    have h1 : 2 * (r * s) + p₁ * (r + s) + 2 * q₁ = 0 := by
      apply mul_left_cancel₀ hA
      linear_combination 2 * hprod + p₁ * hsum + 2 * q₁ * hAd - 2 * p₁ * hBd
    have h2 : 2 * (r * s) + p₂ * (r + s) + 2 * q₂ = 0 := by
      apply mul_left_cancel₀ hA
      linear_combination 2 * hprod + p₂ * hsum + 2 * q₂ * hAd - 2 * p₂ * hBd
    refine ⟨s, r, 1, a * (r ^ 2 + p₁ * r + q₁), a * (s ^ 2 + p₁ * s + q₁),
      r ^ 2 + p₂ * r + q₂, s ^ 2 + p₂ * s + q₂, ?_, ?_⟩
    · intro h0
      have : s = r := by linarith
      rw [this] at hsA
      linarith
    · intro t ht
      rw [hP]
      simp only [one_mul] at ht ⊢
      have e1 : ((s * t + r) / (t + 1)) ^ 2 + p₁ * ((s * t + r) / (t + 1)) + q₁ =
          ((r ^ 2 + p₁ * r + q₁) + (s ^ 2 + p₁ * s + q₁) * t ^ 2) / (t + 1) ^ 2 := by
        field_simp
        linear_combination t * h1
      have e2 : ((s * t + r) / (t + 1)) ^ 2 + p₂ * ((s * t + r) / (t + 1)) + q₂ =
          ((r ^ 2 + p₂ * r + q₂) + (s ^ 2 + p₂ * s + q₂) * t ^ 2) / (t + 1) ^ 2 := by
        field_simp
        linear_combination t * h2
      rw [e1, e2]
      field_simp

/-- A non-real root of the first factor. -/
lemma rep_of_neg (P : ℝ[X]) (a p₁ q₁ p₂ q₂ : ℝ)
    (hP : ∀ x, P.eval x = a * (x ^ 2 + p₁ * x + q₁) * (x ^ 2 + p₂ * x + q₂))
    (h : p₁ ^ 2 - 4 * q₁ < 0) : ReducesToEvenForm P := by
  by_cases hp : p₂ = p₁
  · subst hp
    refine ⟨1, -p₂ / 2, 0, a * (q₁ - p₂ ^ 2 / 4), a, q₂ - p₂ ^ 2 / 4, 1, by norm_num, ?_⟩
    intro t _
    rw [hP]
    simp only [zero_mul, zero_add, div_one, one_pow]
    ring
  · apply rep_of_res P a p₁ q₁ p₂ q₂ hP
    have h1 : 0 < (p₂ - p₁) ^ 2 := by
      have : p₂ - p₁ ≠ 0 := sub_ne_zero.2 hp
      positivity
    nlinarith [mul_pos h1 (sub_pos.2 h), sq_nonneg (2 * (q₂ - q₁) - p₁ * (p₂ - p₁))]

lemma mult_three (a r s : ℝ) (ha : a ≠ 0) (hrs : r ≠ s) :
    (C a * (X - C r) ^ 3 * (X - C s) : ℝ[X]).rootMultiplicity r = 3 := by
  have h0 : (C a * (X - C s) : ℝ[X]) ≠ 0 :=
    mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero s)
  have e : (C a * (X - C r) ^ 3 * (X - C s) : ℝ[X]) = (C a * (X - C s)) * (X - C r) ^ 3 := by ring
  rw [e, rootMultiplicity_mul_X_sub_C_pow h0, rootMultiplicity_eq_zero, zero_add]
  simp [IsRoot, ha, sub_ne_zero.2 hrs]

lemma rep_triple (P : ℝ[X]) (a r s : ℝ) (ha : a ≠ 0)
    (hP : ∀ x, P.eval x = a * (x - r) ^ 3 * (x - s))
    (hm : ∀ r : ℝ, P.rootMultiplicity r ≠ 3) : ReducesToEvenForm P := by
  by_cases hrs : r = s
  · subst hrs
    refine ⟨1, r, 0, 0, a, 0, 1, by norm_num, ?_⟩
    intro t _
    rw [hP]
    simp only [zero_mul, zero_add, div_one, one_pow]
    ring
  · exfalso
    apply hm r
    have : P = C a * (X - C r) ^ 3 * (X - C s) := by
      apply Polynomial.funext
      intro x
      rw [hP]
      simp
    rw [this]
    exact mult_three a r s ha hrs

lemma rep_real (P : ℝ[X]) (a x₁ x₂ x₃ x₄ : ℝ) (ha : a ≠ 0)
    (hP : ∀ x, P.eval x = a * (x - x₁) * (x - x₂) * (x - x₃) * (x - x₄))
    (hm : ∀ r : ℝ, P.rootMultiplicity r ≠ 3) : ReducesToEvenForm P := by
  by_cases h1 : 0 < (x₁ - x₃) * (x₁ - x₄) * (x₂ - x₃) * (x₂ - x₄)
  · apply rep_of_res P a (-(x₁ + x₂)) (x₁ * x₂) (-(x₃ + x₄)) (x₃ * x₄)
    · intro x; rw [hP]; ring
    · convert h1 using 1; ring
  by_cases h2 : 0 < (x₁ - x₂) * (x₁ - x₄) * (x₃ - x₂) * (x₃ - x₄)
  · apply rep_of_res P a (-(x₁ + x₃)) (x₁ * x₃) (-(x₂ + x₄)) (x₂ * x₄)
    · intro x; rw [hP]; ring
    · convert h2 using 1; ring
  by_cases h3 : 0 < (x₁ - x₂) * (x₁ - x₃) * (x₄ - x₂) * (x₄ - x₃)
  · apply rep_of_res P a (-(x₁ + x₄)) (x₁ * x₄) (-(x₂ + x₃)) (x₂ * x₃)
    · intro x; rw [hP]; ring
    · convert h3 using 1; ring
  push Not at h1 h2 h3
  have key : ((x₁ - x₂) * (x₃ - x₄)) ^ 2 + ((x₁ - x₃) * (x₂ - x₄)) ^ 2
      + ((x₁ - x₄) * (x₂ - x₃)) ^ 2 ≤ 0 := by nlinarith
  have k1 : (x₁ - x₂) * (x₃ - x₄) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    nlinarith [sq_nonneg ((x₁ - x₂) * (x₃ - x₄)), sq_nonneg ((x₁ - x₃) * (x₂ - x₄)),
      sq_nonneg ((x₁ - x₄) * (x₂ - x₃))]
  have k2 : (x₁ - x₃) * (x₂ - x₄) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    nlinarith [sq_nonneg ((x₁ - x₂) * (x₃ - x₄)), sq_nonneg ((x₁ - x₃) * (x₂ - x₄)),
      sq_nonneg ((x₁ - x₄) * (x₂ - x₃))]
  have k3 : (x₁ - x₄) * (x₂ - x₃) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    nlinarith [sq_nonneg ((x₁ - x₂) * (x₃ - x₄)), sq_nonneg ((x₁ - x₃) * (x₂ - x₄)),
      sq_nonneg ((x₁ - x₄) * (x₂ - x₃))]
  have hc : (x₁ = x₂ ∧ x₁ = x₃) ∨ (x₁ = x₂ ∧ x₁ = x₄) ∨ (x₁ = x₃ ∧ x₁ = x₄) ∨
      (x₂ = x₃ ∧ x₂ = x₄) := by
    simp only [mul_eq_zero, sub_eq_zero] at k1 k2 k3
    grind
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · subst h; subst h'
    exact rep_triple P a x₁ x₄ ha (fun x => by rw [hP]; ring) hm
  · subst h; subst h'
    exact rep_triple P a x₁ x₃ ha (fun x => by rw [hP]; ring) hm
  · subst h; subst h'
    exact rep_triple P a x₁ x₂ ha (fun x => by rw [hP]; ring) hm
  · subst h; subst h'
    exact rep_triple P a x₂ x₁ ha (fun x => by rw [hP]; ring) hm

lemma split_quad (p q : ℝ) (h : 0 ≤ p ^ 2 - 4 * q) :
    ∃ u v : ℝ, ∀ x : ℝ, x ^ 2 + p * x + q = (x - u) * (x - v) := by
  refine ⟨(-p + √(p ^ 2 - 4 * q)) / 2, (-p - √(p ^ 2 - 4 * q)) / 2, fun x => ?_⟩
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt h

/-- A root of multiplicity exactly three is an obstruction. -/
lemma no_rep (P : ℝ[X]) (hd : P.natDegree = 4) (r : ℝ) (hr : P.rootMultiplicity r = 3) :
    ¬ ReducesToEvenForm P := by
  rintro ⟨α, β, γ, M₁, N₁, M₂, N₂, hdet, H⟩
  have hP0 : P ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨Q, hQ, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 r
  rw [hr] at hQ
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hnd
  have hQd : Q.natDegree ≤ 1 := by
    have h1 := congrArg natDegree hQ
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) hQ0, natDegree_pow,
      natDegree_X_sub_C, hd] at h1
    omega
  obtain ⟨c, d, hcd⟩ := exists_eq_X_add_C_of_natDegree_le_one hQd
  have hQr : c * r + d ≠ 0 := by
    intro h0
    apply hnd
    rw [dvd_iff_isRoot, hcd]
    simpa [IsRoot] using h0
  have hev : ∀ x, P.eval x = (x - r) ^ 3 * (c * x + d) := by
    intro x
    rw [hQ, hcd]
    simp
  obtain ⟨A, hA⟩ : ∃ A, A = α - r * γ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = β - r := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = c * α + d * γ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = c * β + d := ⟨_, rfl⟩
  have hdet' : A * F - B * E ≠ 0 := by
    have : A * F - B * E = (α - β * γ) * (c * r + d) := by rw [hA, hB, hE, hF]; ring
    rw [this]
    exact mul_ne_zero hdet hQr
  have H1 : ∀ t : ℝ, γ * t + 1 ≠ 0 →
      (A * t + B) ^ 3 * (E * t + F) = (M₁ + N₁ * t ^ 2) * (M₂ + N₂ * t ^ 2) := by
    intro t ht
    have h := H t ht
    rw [hev] at h
    have e : ((α * t + β) / (γ * t + 1) - r) ^ 3 * (c * ((α * t + β) / (γ * t + 1)) + d) =
        ((A * t + B) ^ 3 * (E * t + F)) / (γ * t + 1) ^ 4 := by
      have e1 : (α * t + β) / (γ * t + 1) - r = (A * t + B) / (γ * t + 1) := by
        rw [eq_div_iff ht, sub_mul, div_mul_cancel₀ _ ht, hA, hB]; ring
      have e2 : c * ((α * t + β) / (γ * t + 1)) + d = (E * t + F) / (γ * t + 1) := by
        rw [eq_div_iff ht, add_mul, mul_assoc, div_mul_cancel₀ _ ht, hE, hF]; ring
      rw [e1, e2, div_pow, div_mul_div_comm, ← pow_succ]
    rw [e] at h
    exact (div_left_inj' (pow_ne_zero 4 ht)).1 h
  have H2 : ∀ t : ℝ, 0 < t → |γ| * t < 1 →
      A ^ 2 * (A * F + 3 * B * E) * t ^ 2 + B ^ 2 * (3 * A * F + B * E) = 0 := by
    intro t ht hs
    have g1 : -|γ| * t ≤ γ * t := mul_le_mul_of_nonneg_right (neg_abs_le γ) ht.le
    have g2 : γ * t ≤ |γ| * t := mul_le_mul_of_nonneg_right (le_abs_self γ) ht.le
    have a1 := H1 t (by intro h0; linarith)
    have a2 := H1 (-t) (by intro h0; linarith)
    have a3 : (2 * t) * (A ^ 2 * (A * F + 3 * B * E) * t ^ 2 + B ^ 2 * (3 * A * F + B * E)) = 0 := by
      linear_combination a1 - a2
    exact (mul_eq_zero.1 a3).resolve_left (by positivity)
  have hg : 0 < |γ| + 1 := by positivity
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (|γ| + 1) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : |γ| * u + u = 1 := by rw [hu]; field_simp
  have b1 := H2 u hu0 (by linarith)
  have b2 := H2 (u / 2) (by linarith) (by
    have := mul_nonneg (abs_nonneg γ) hu0.le
    linarith)
  have c3 : A ^ 2 * (A * F + 3 * B * E) = 0 := by
    have : (3 / 4 * u ^ 2) * (A ^ 2 * (A * F + 3 * B * E)) = 0 := by linear_combination b1 - b2
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have c1 : B ^ 2 * (3 * A * F + B * E) = 0 := by
    rw [c3] at b1; linarith
  rcases mul_eq_zero.1 c3 with h | h
  · have hA0 : A = 0 := by simpa using h
    rw [hA0] at c1 hdet'
    have hBE : B * E ≠ 0 := by intro h; apply hdet'; linarith
    have hB0 : B ≠ 0 := left_ne_zero_of_mul hBE
    rcases mul_eq_zero.1 c1 with h | h
    · exact hB0 (by simpa using h)
    · exact hBE (by linarith)
  · rcases mul_eq_zero.1 c1 with h' | h'
    · have hB0 : B = 0 := by simpa using h'
      rw [hB0] at h hdet'
      apply hdet'; linarith
    · apply hdet'; linarith

end OMA.P_mo_331428_c2

open Polynomial OMA.S_mo_331428_c2 OMA.P_mo_331428_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_331428_c2.main := by
  intro P a p₁ q₁ p₂ q₂ ha hP
  have hev : ∀ x, P.eval x = a * (x ^ 2 + p₁ * x + q₁) * (x ^ 2 + p₂ * x + q₂) := by
    intro x; rw [hP]; simp
  constructor
  · intro h r hr
    refine no_rep P ?_ r hr h
    rw [hP]
    compute_degree!
  · intro hm
    by_cases h1 : p₁ ^ 2 - 4 * q₁ < 0
    · exact rep_of_neg P a p₁ q₁ p₂ q₂ hev h1
    by_cases h2 : p₂ ^ 2 - 4 * q₂ < 0
    · exact rep_of_neg P a p₂ q₂ p₁ q₁ (fun x => by rw [hev]; ring) h2
    push Not at h1 h2
    obtain ⟨u, v, huv⟩ := split_quad p₁ q₁ h1
    obtain ⟨u', v', huv'⟩ := split_quad p₂ q₂ h2
    exact rep_real P a u v u' v' ha (fun x => by rw [hev, huv, huv']; ring) hm
