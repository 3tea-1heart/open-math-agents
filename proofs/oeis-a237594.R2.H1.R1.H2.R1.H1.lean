import OMAReductions.R_oeis_a237594_R2_H1_R1_H2_R1

-- Step oeis-a237594.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a237594.R2.H1.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ q r : ℕ, 300 < q → q ≤ 600 → q.Prime → r.Prime → q = 2*r+1 → 7 < q → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) →     ∃ p : ℕ, p.Prime ∧ 2 * p < q ∧ ((Nat.bell p : ℕ) : ZMod q) ≠ -1 ∧       ¬ IsSquare ((Nat.bell p : ℕ) : ZMod q)

private lemma not_isSquare_of_pow_ne_one {q : ℕ} [Fact q.Prime] {a : ZMod q}
    (ha0 : a ≠ 0) (hpow : a ^ ((q - 1) / 2) ≠ 1) (heven : 2 * ((q - 1) / 2) = q - 1) :
    ¬ IsSquare a := by
  rintro ⟨x, rfl⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact ha0 (by simp)
  have h1 : (x * x) ^ ((q - 1) / 2) = x ^ (q - 1) := by
    rw [← sq, ← pow_mul, heven]
  rw [h1, ZMod.pow_card_sub_one_eq_one hx0] at hpow
  exact hpow rfl

private lemma pow52_359 : (52 : ZMod 359) ^ 179 = 358 := by
  have h2 : (52 : ZMod 359) ^ 2 = 191 := by decide
  have h4 : (52 : ZMod 359) ^ 4 = 222 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; decide
  have h8 : (52 : ZMod 359) ^ 8 = 101 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h4]; decide
  have h16 : (52 : ZMod 359) ^ 16 = 149 := by rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, h8]; decide
  have h32 : (52 : ZMod 359) ^ 32 = 302 := by rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]; decide
  have h64 : (52 : ZMod 359) ^ 64 = 18 := by rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h32]; decide
  have h128 : (52 : ZMod 359) ^ 128 = 324 := by rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h64]; decide
  rw [show (179 : ℕ) = 128 + 32 + 16 + 2 + 1 by rfl, pow_add, pow_add, pow_add, pow_add, pow_one, h128, h32, h16, h2]
  decide

private lemma pow52_479 : (52 : ZMod 479) ^ 239 = 478 := by
  have h2 : (52 : ZMod 479) ^ 2 = 309 := by decide
  have h4 : (52 : ZMod 479) ^ 4 = 160 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; decide
  have h8 : (52 : ZMod 479) ^ 8 = 213 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h4]; decide
  have h16 : (52 : ZMod 479) ^ 16 = 343 := by rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, h8]; decide
  have h32 : (52 : ZMod 479) ^ 32 = 294 := by rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]; decide
  have h64 : (52 : ZMod 479) ^ 64 = 216 := by rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h32]; decide
  have h128 : (52 : ZMod 479) ^ 128 = 193 := by rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h64]; decide
  rw [show (239 : ℕ) = 128 + 64 + 32 + 8 + 4 + 2 + 1 by rfl, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_one, h128, h64, h32, h8, h4, h2]
  decide

private lemma bell_five : Nat.bell 5 = 52 := by
  have hiic : ∀ k : ℕ, Finset.Iic k = Finset.range (k + 1) := fun k => by
    ext x; simp
  have b0 : Nat.bell 0 = 1 := Nat.bell_zero
  have b1 : Nat.bell 1 = 1 := by rw [Nat.bell_succ, hiic]; simp [b0]
  have b2 : Nat.bell 2 = 2 := by rw [Nat.bell_succ, hiic]; simp [Finset.sum_range_succ, b0, b1]
  have b3 : Nat.bell 3 = 5 := by rw [Nat.bell_succ, hiic]; simp [Finset.sum_range_succ, b0, b1, b2]
  have b4 : Nat.bell 4 = 15 := by rw [Nat.bell_succ, hiic]; simp [Finset.sum_range_succ, b0, b1, b2, b3]
  rw [Nat.bell_succ, hiic]
  simp [Finset.sum_range_succ, b0, b1, b2, b3, b4]
  decide

theorem OMA.solution : OMA.R_oeis_a237594_R2_H1_R1_H2_R1.H1 := by
  intro q r hlo hhi hq hr hqr _ h8 h5
  have hq_cases : q = 311 ∨ q = 319 ∨ q = 351 ∨ q = 359 ∨ q = 391 ∨ q = 399 ∨
      q = 431 ∨ q = 439 ∨ q = 471 ∨ q = 479 ∨ q = 511 ∨ q = 519 ∨
      q = 551 ∨ q = 559 ∨ q = 591 ∨ q = 599 := by omega
  rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hr' : r = 155 := by omega
    subst hr'
    exact absurd hr (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · refine ⟨5, by norm_num, by omega, ?_, ?_⟩
    · rw [bell_five]
      decide
    · rw [bell_five]
      have h52_0 : ((52 : ℕ) : ZMod 359) ≠ 0 := by decide
      have h358 : (358 : ZMod 359) ≠ 1 := by decide
      have : Fact (Nat.Prime 359) := ⟨by norm_num⟩
      refine not_isSquare_of_pow_ne_one h52_0 ?_ (by omega)
      change (52 : ZMod 359) ^ 179 ≠ 1
      rw [pow52_359]
      exact h358
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · have hr' : r = 215 := by omega
    subst hr'
    exact absurd hr (by norm_num)
  · have hr' : r = 219 := by omega
    subst hr'
    exact absurd hr (by norm_num)
  · exact absurd hq (by norm_num)
  · refine ⟨5, by norm_num, by omega, ?_, ?_⟩
    · rw [bell_five]
      decide
    · rw [bell_five]
      have h52_0 : ((52 : ℕ) : ZMod 479) ≠ 0 := by decide
      have h478 : (478 : ZMod 479) ≠ 1 := by decide
      have : Fact (Nat.Prime 479) := ⟨by norm_num⟩
      refine not_isSquare_of_pow_ne_one h52_0 ?_ (by omega)
      change (52 : ZMod 479) ^ 239 ≠ 1
      rw [pow52_479]
      exact h478
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · have hr' : r = 299 := by omega
    subst hr'
    exact absurd hr (by norm_num)

