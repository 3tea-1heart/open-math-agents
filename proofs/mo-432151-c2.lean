import OMAStatements.S_mo_432151_c2

namespace OMA.P_mo_432151_c2
open MvPolynomial OMA.S_mo_432151_c2

abbrev A := MvPolynomial ℕ ℝ
noncomputable abbrev I : Ideal A := Ideal.span (Set.range fun i : ℕ => (X i : A) ^ 2)

/-- The Euler derivation. -/
noncomputable def E : Derivation ℝ A A := mkDerivation ℝ (fun i => (X i : A))

lemma coeff_E (G : A) : ∀ m : ℕ →₀ ℕ, coeff m (E G) = (m.degree : ℝ) * coeff m G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    intro m
    have : E (C a) = 0 := by simp [E]
    rw [this, coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  | add p q hp hq => intro m; simp only [map_add, coeff_add, hp, hq]; ring
  | mul_X p i hp =>
    intro m
    have h : E (p * X i) = E p * X i + p * X i := by
      rw [Derivation.leibniz]
      have : E (X i) = X i := by simp [E]
      rw [this]; simp only [smul_eq_mul]; ring
    rw [h, coeff_add, coeff_mul_X', coeff_mul_X']
    split_ifs with hi
    · rw [hp]
      have : m.degree = (m - Finsupp.single i 1).degree + 1 := by
        have h1 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
          apply tsub_add_cancel_of_le
          rw [Finsupp.single_le_iff]
          have := Finsupp.mem_support_iff.1 hi
          omega
        conv_lhs => rw [← h1]
        rw [map_add, Finsupp.degree_single]
      rw [this]; push_cast; ring
    · simp

lemma mem_I (G : A) : G ∈ I ↔ ∀ m ∈ G.support, ∃ i : ℕ, Finsupp.single i 2 ≤ m := by
  have : I = Ideal.span ((fun s => monomial s (1 : ℝ)) '' (Set.range fun i : ℕ => Finsupp.single i 2)) := by
    rw [← Set.range_comp]
    have h : (fun i : ℕ => (X i : A) ^ 2) =
        (fun s => monomial s (1 : ℝ)) ∘ fun i : ℕ => Finsupp.single i 2 := by
      funext i
      simp [X_pow_eq_monomial]
    rw [← h]
  rw [this, mem_ideal_span_monomial_image]
  simp

lemma mem_of_E (G : A) (h0 : constantCoeff G = 0) (h : E G ∈ I) : G ∈ I := by
  rw [mem_I] at h ⊢
  intro m hm
  apply h
  rw [mem_support_iff] at hm ⊢
  rw [coeff_E]
  refine mul_ne_zero ?_ hm
  intro hd
  have hd' : m.degree = 0 := by exact_mod_cast hd
  rw [Finsupp.degree_eq_zero_iff] at hd'
  subst hd'
  exact hm h0

lemma const_of_mem (G : A) (h : G ∈ I) : constantCoeff G = 0 := by
  have : I ≤ RingHom.ker (constantCoeff : A →+* ℝ) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp [RingHom.mem_ker]
  exact this h

/-- The common zeros of the partial derivatives of `x⁴ + x²y³ + y⁵`. -/
lemma key (u v : R) (h1 : 4 * u ^ 3 + 2 * u * v ^ 3 = 0) (h2 : 3 * u ^ 2 * v ^ 2 + 5 * v ^ 4 = 0)
    (hu : u ^ 6 = 0) (hv : v ^ 6 = 0) : u ^ 4 + u ^ 2 * v ^ 3 + v ^ 5 = 0 := by
  obtain ⟨U, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨V, rfl⟩ := Ideal.Quotient.mk_surjective v
  have h1' : 4 * U ^ 3 + 2 * U * V ^ 3 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h1]
    simp only [map_add, map_mul, map_pow]; rfl
  have h2' : 3 * U ^ 2 * V ^ 2 + 5 * V ^ 4 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h2]
    simp only [map_add, map_mul, map_pow]; rfl
  have hU : constantCoeff U = 0 := by
    have := const_of_mem (U ^ 6) (by rw [← Ideal.Quotient.eq_zero_iff_mem, ← hu]; simp)
    simpa using this
  have hV : constantCoeff V = 0 := by
    have := const_of_mem (V ^ 6) (by rw [← Ideal.Quotient.eq_zero_iff_mem, ← hv]; simp)
    simpa using this
  have : U ^ 4 + U ^ 2 * V ^ 3 + V ^ 5 ∈ I := by
    apply mem_of_E
    · simp [hU, hV]
    · have : E (U ^ 4 + U ^ 2 * V ^ 3 + V ^ 5) =
          (4 * U ^ 3 + 2 * U * V ^ 3) * E U + (3 * U ^ 2 * V ^ 2 + 5 * V ^ 4) * E V := by
        simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
      rw [this]
      exact I.add_mem (I.mul_mem_right _ h1') (I.mul_mem_right _ h2')
  rw [← Ideal.Quotient.eq_zero_iff_mem] at this
  rw [← this]; simp

abbrev B := MvPolynomial (Fin 2) ℝ

noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

lemma mon_eq (a b : ℕ) (r : ℝ) : (C r * X 0 ^ a * X 1 ^ b : B) = monomial (mon a b) r := by
  rw [mon, X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul]; simp

lemma mon_le (a b c d : ℕ) : mon a b ≤ mon c d ↔ a ≤ c ∧ b ≤ d := by
  rw [Finsupp.le_def, Fin.forall_fin_two]; simp [mon]

lemma mon_sub (a b c d : ℕ) : mon c d - mon a b = mon (c - a) (d - b) := by
  ext i; fin_cases i <;> simp [mon]

lemma mon_inj (a b c d : ℕ) : mon a b = mon c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa [mon] using DFunLike.congr_fun h 0, by simpa [mon] using DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

noncomputable def P : Fin 4 → B :=
  ![monomial (mon 3 0) 4 + monomial (mon 1 3) 2, monomial (mon 2 2) 3 + monomial (mon 0 4) 5,
    monomial (mon 6 0) 1, monomial (mon 0 6) 1]

noncomputable def g : B := monomial (mon 4 0) 1 + monomial (mon 2 3) 1 + monomial (mon 0 5) 1

noncomputable def phi (h : B) : ℝ :=
  coeff (mon 2 3) h - 1 / 2 * coeff (mon 4 0) h - 3 / 5 * coeff (mon 0 5) h

lemma phi_add (a b : B) : phi (a + b) = phi a + phi b := by simp only [phi, coeff_add]; ring

lemma phi_mul (c : B) (j : Fin 4) : phi (c * P j) = 0 := by
  fin_cases j <;>
    simp [phi, P, mul_add, coeff_mul_monomial', mon_le, mon_sub] <;> ring

lemma g_not_mem : g ∉ Ideal.span (Set.range P) := by
  intro h
  rw [Ideal.mem_span_range_iff_exists_fun] at h
  obtain ⟨c, hc⟩ := h
  have h1 : phi g = 0 := by
    rw [← hc, Fin.sum_univ_four]
    simp only [phi_add, phi_mul, add_zero]
  have h2 : phi g = -1 / 10 := by
    simp [phi, g, coeff_monomial, mon_inj]; norm_num
  rw [h2] at h1; norm_num at h1

/-- The augmentation `R → ℝ`. -/
noncomputable def aug : R →+* ℝ := Ideal.Quotient.lift I constantCoeff const_of_mem

lemma aug_alg : aug.comp (algebraMap ℝ R) = RingHom.id ℝ := by
  ext r
  change aug (Ideal.Quotient.mk I (C r)) = r
  simp [aug]

lemma aeval_mon (s : Fin 2 → R) (a b : ℕ) (r : ℝ) :
    aeval s (monomial (mon a b) r) = algebraMap ℝ R r * s 0 ^ a * s 1 ^ b := by
  rw [← mon_eq]; simp

end OMA.P_mo_432151_c2

open MvPolynomial OMA.S_mo_432151_c2 OMA.P_mo_432151_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432151_c2.main) := by
  intro H
  have h := H 2 4 P (map (algebraMap ℝ R) g) ?_ ?_ ?_
  · apply g_not_mem
    have h' := Ideal.mem_map_of_mem (map aug) h
    rw [Ideal.map_span, ← Set.range_comp, map_map, aug_alg, map_id] at h'
    convert h' using 3
    funext j
    simp only [Function.comp, map_map, aug_alg, map_id]
  · intro j
    have h0 : ∀ a b : ℕ, (mon a b = 0) ↔ (a = 0 ∧ b = 0) := by
      intro a b
      have := mon_inj a b 0 0
      simpa [mon] using this
    fin_cases j <;> simp [P, constantCoeff_monomial, h0]
  · refine ⟨5, fun i => Ideal.subset_span ?_⟩
    fin_cases i
    · refine ⟨2, ?_⟩
      simp [P, ← mon_eq]
    · refine ⟨3, ?_⟩
      simp [P, ← mon_eq]
  · intro s hs
    rw [eval_map, ← aeval_def]
    have e0 := hs 0
    have e1 := hs 1
    have e2 := hs 2
    have e3 := hs 3
    simp only [P, Matrix.cons_val, map_add, aeval_mon, map_one, map_ofNat, pow_zero, mul_one,
      one_mul, pow_one] at e0 e1 e2 e3
    have := key (s 0) (s 1) e0 e1 e2 e3
    simpa [g, aeval_mon] using this
