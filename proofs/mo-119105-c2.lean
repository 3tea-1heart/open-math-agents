import OMAStatements.S_mo_119105_c2

namespace OMA.P_mo_119105_c2
open OMA.S_mo_119105_c2 Finset

lemma sum_reps {p k : ℕ} [NeZero p] (A : Fin k → Finset (ZMod p)) (f : ZMod p → ℂ) :
    ∑ a, (reps A a : ℂ) * f a = ∑ v ∈ Fintype.piFinset A, f (∑ i, v i) := by
  rw [← Finset.sum_fiberwise (Fintype.piFinset A) (fun v => ∑ i, v i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f a)
    (fun v hv => by rw [(Finset.mem_filter.mp hv).2])]
  simp [reps]

lemma key {p k : ℕ} [Fact p.Prime] (A : Fin k → Finset (ZMod p)) (hA : ∀ i, A i = {0, 1})
    (h4p : (4 : ℝ) ≤ p)
    (C : ℝ) (hC : 1 ≤ C) (h : ∀ a b : ZMod p, (reps A a : ℝ) ≤ C * reps A b) :
    1 - k * (Real.pi / p) ^ 2 ≤ 1 - 1 / C := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set χ : AddChar (ZMod p) ℂ := ZMod.stdAddChar with hχ
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have e1 : ∑ a, (reps A a : ℂ) * χ a = (1 + χ 1) ^ k := by
    rw [sum_reps]
    have hs : ∀ v : Fin k → ZMod p, χ (∑ i, v i) = ∏ i, χ (v i) := fun v =>
      map_prod χ.toMonoidHom (fun i => Multiplicative.ofAdd (v i)) Finset.univ
    simp_rw [hs]
    rw [← Finset.prod_univ_sum A (fun _ x => χ x)]
    simp [hA, Finset.sum_pair h01]
  have e2 : ∑ a, (reps A a : ℝ) = 2 ^ k := by
    have := sum_reps A (fun _ => 1)
    simp [hA, Finset.card_pair h01] at this
    exact_mod_cast this
  have e3 : ∑ a, χ a = 0 := by
    apply AddChar.sum_eq_zero_of_ne_one
    intro h1
    have := ZMod.injective_stdAddChar (N := p) (a₁ := 0) (a₂ := 1)
    apply h01
    apply this
    rw [← hχ, h1]; simp
  obtain ⟨b, hb⟩ := Finite.exists_min (fun a => reps A a)
  set m : ℝ := (reps A b : ℝ) with hm
  have e4 : (2 : ℝ) ^ k ≤ p * (C * m) := by
    rw [← e2]
    calc _ ≤ ∑ a : ZMod p, C * m := Finset.sum_le_sum fun a _ => h a b
      _ = _ := by simp [ZMod.card]
  have e5 : ‖(1 + χ 1) ^ k‖ ≤ 2 ^ k - p * m := by
    have : (1 + χ 1) ^ k = ∑ a, (((reps A a : ℝ) - m : ℝ) : ℂ) * χ a := by
      rw [← e1]
      push_cast
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e3]
      simp
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ a : ZMod p, ‖(((reps A a : ℝ) - m : ℝ) : ℂ) * χ a‖ = (reps A a : ℝ) - m := by
      intro a
      rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_of_nonneg]
      have := hb a
      rw [sub_nonneg, hm]
      exact_mod_cast this
    simp_rw [this]
    rw [Finset.sum_sub_distrib, e2]
    simp [ZMod.card]
  have e6 : 4 * (1 - (Real.pi / p) ^ 2) ≤ ‖1 + χ 1‖ ^ 2 := by
    have h1 : χ 1 = Complex.exp ((2 * Real.pi / p : ℝ) * Complex.I) := by
      have := ZMod.stdAddChar_coe (N := p) 1
      rw [hχ]
      rw [Int.cast_one] at this
      rw [this]
      congr 1
      push_cast
      ring
    have h2 : ‖1 + χ 1‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / p) := by
      rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi / p)]
    rw [h2]
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / p)
    have h3 : (2 * Real.pi / p) ^ 2 = 4 * (Real.pi / p) ^ 2 := by ring
    rw [h3] at this
    linarith
  have hs : (Real.pi / p) ^ 2 ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one hp0]
    exact Real.pi_le_four.trans h4p
  have e7 : 1 - k * (Real.pi / p) ^ 2 ≤ (1 - (Real.pi / p) ^ 2) ^ k := by
    have := one_add_mul_le_pow (a := -(Real.pi / p) ^ 2) (by linarith) k
    calc _ = 1 + k * (-(Real.pi / p) ^ 2) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  refine e7.trans ?_
  have h4 : (4 * (1 - (Real.pi / p) ^ 2)) ^ k ≤ (2 ^ k - p * m) ^ 2 := by
    calc _ ≤ (‖1 + χ 1‖ ^ 2) ^ k := pow_le_pow_left₀ (by linarith) e6 k
      _ = ‖(1 + χ 1) ^ k‖ ^ 2 := by rw [norm_pow]; ring
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) e5 2
  have hT : (0 : ℝ) < 2 ^ k := by positivity
  have h5 : (2 : ℝ) ^ k - p * m ≤ 2 ^ k * (1 - 1 / C) := by
    have : (2 : ℝ) ^ k / C ≤ p * m := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h6 : (2 : ℝ) ^ k * (1 - 1 / C) = 2 ^ k - 2 ^ k / C := by ring
    linarith
  have h7 : 0 ≤ (2 : ℝ) ^ k - p * m := (norm_nonneg _).trans e5
  have h8 : (0 : ℝ) ≤ 1 - 1 / C := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hC
  have h9 : (1 : ℝ) - 1 / C ≤ 1 := by
    have : 0 ≤ 1 / C := by positivity
    linarith
  have h10 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, h10] at h4
  have h11 : ((2 : ℝ) ^ k) ^ 2 * (1 - (Real.pi / p) ^ 2) ^ k ≤ (2 ^ k) ^ 2 * (1 - 1 / C) := by
    calc _ ≤ _ := h4
      _ ≤ (2 ^ k * (1 - 1 / C)) ^ 2 := pow_le_pow_left₀ h7 h5 2
      _ = (2 ^ k) ^ 2 * ((1 - 1 / C) * (1 - 1 / C)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
  exact le_of_mul_le_mul_left h11 (by positivity)

end OMA.P_mo_119105_c2

open OMA.S_mo_119105_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_119105_c2.main) := by
  rintro ⟨K, C, h⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max K 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 1 * n * Real.pi ^ 2)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 4)
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hC : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hNp : (N : ℝ) ≤ p := by exact_mod_cast (le_max_left _ _).trans hpN
  have h4p : (4 : ℝ) ≤ p := by exact_mod_cast (le_max_right _ _).trans hpN
  have hK : K ≤ n := (le_max_left _ _).trans hn
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h1 := h p hp (n * p) (fun _ => {0, 1}) (fun _ => by simp) (by
    simp [Finset.card_pair h01]
    nlinarith)
  have h2 := OMA.P_mo_119105_c2.key (p := p) (k := n * p) (fun _ => {0, 1}) (fun _ => rfl) h4p
    (max C 1) hC (fun a b => (h1 a b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
  have h3 : ((n * p : ℕ) : ℝ) * (Real.pi / p) ^ 2 = n * Real.pi ^ 2 / p := by
    push_cast; field_simp
  rw [h3] at h2
  have h5 : 1 / max C 1 ≤ n * Real.pi ^ 2 / p := by linarith
  rw [div_le_div_iff₀ (by linarith) hp0] at h5
  nlinarith
