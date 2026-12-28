import OMAStatements.S_oeis_a195557

open OMA.S_oeis_a195557 PowerSeries

private lemma block_inv (m : ℕ) :
    0 < (block m).1.1 ∧ 0 < (block m).1.2 ∧
    0 < (block m).2.1.1 ∧ 0 < (block m).2.1.2 ∧
    0 < (block m).2.2.1 ∧ 0 < (block m).2.2.2 ∧
    (block m).2.1.1 * (block m).2.2.2 - (block m).2.1.2 * (block m).2.2.1 = (-1) ^ m ∧
    (block m).1.1 % 2 = 1 ∧ (block m).1.2 % 2 = 1 ∧
    ((block m).2.1.1 + (block m).2.2.1) % 2 = 1 ∧ ((block m).2.1.2 + (block m).2.2.2) % 2 = 1 ∧
    ((block m).2.1.1 + (block m).2.1.2) % 2 = 1 ∧ ((block m).2.2.1 + (block m).2.2.2) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    obtain ⟨_, _, hp1, hp2, hr1, hr2, hdet, _, _, hpr1, hpr2, hp12, hr12⟩ := ih
    dsimp [block, add, twice]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
    rw [pow_succ, ← hdet]; ring

private lemma block_rec (m : ℕ) :
    (block (m + 2)).1.1 = 6 * (block (m + 1)).1.1 + (block m).1.1 ∧
    (block (m + 2)).1.2 = 6 * (block (m + 1)).1.2 + (block m).1.2 ∧
    (block (m + 2)).2.1.1 = 6 * (block (m + 1)).2.1.1 + (block m).2.1.1 ∧
    (block (m + 2)).2.1.2 = 6 * (block (m + 1)).2.1.2 + (block m).2.1.2 ∧
    (block (m + 2)).2.2.1 = 6 * (block (m + 1)).2.2.1 + (block m).2.2.1 ∧
    (block (m + 2)).2.2.2 = 6 * (block (m + 1)).2.2.2 + (block m).2.2.2 := by
  cases m with
  | zero => decide
  | succ k =>
    dsimp [block, add, twice]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma conv_rec (n : ℕ) :
    (conv (n + 6)).1 = 6 * (conv (n + 3)).1 + (conv n).1 ∧
    (conv (n + 6)).2 = 6 * (conv (n + 3)).2 + (conv n).2 := by
  have h := block_rec (n / 3)
  simp only [conv, show (n + 6) / 3 = n / 3 + 2 by omega,
    show (n + 3) / 3 = n / 3 + 1 by omega, show (n + 6) % 3 = n % 3 by omega,
    show (n + 3) % 3 = n % 3 by omega]
  split_ifs <;> [exact ⟨h.1, h.2.1⟩; exact ⟨h.2.2.1, h.2.2.2.1⟩; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩]

private lemma cop_det {x y a b : ℤ} {m : ℕ} (h : x * b - y * a = (-1) ^ m) : IsCoprime x y :=
  ⟨(-1) ^ m * b, -((-1) ^ m * a), by
    have : ((-1 : ℤ) ^ m) ^ 2 = 1 := by simp [← pow_mul]
    linear_combination (-1 : ℤ) ^ m * h + this⟩

private lemma cop_sub {x y : ℤ} (h : IsCoprime x y) : IsCoprime (x ^ 2 - y ^ 2) (x * y) := by
  have h1 : IsCoprime (x ^ 2 - y ^ 2) x := by
    rw [show x ^ 2 - y ^ 2 = -y ^ 2 + x * x by ring]
    exact (h.symm.pow_left (m := 2)).neg_left.add_mul_left_left x
  have h2 : IsCoprime (x ^ 2 - y ^ 2) y := by
    rw [show x ^ 2 - y ^ 2 = x ^ 2 + y * -y by ring]
    exact (h.pow_left (m := 2)).add_mul_left_left (-y)
  exact h1.mul_right h2

private lemma num_eq {x y d : ℤ} (hx : 0 < x) (hy : 0 < y) (hc : IsCoprime x y)
    (h : d = 1 ∧ (x + y) % 2 = 1 ∨ d = 2 ∧ x % 2 = 1 ∧ y % 2 = 1) :
    (((x : ℚ) ^ 2 - (y : ℚ) ^ 2) / (2 * (x : ℚ) * (y : ℚ))).num * d = x ^ 2 - y ^ 2 := by
  have hcs := cop_sub hc
  rcases h with ⟨rfl, hp⟩ | ⟨rfl, hx2, hy2⟩
  · have e : ((x : ℚ) ^ 2 - (y : ℚ) ^ 2) / (2 * x * y) =
        ((x ^ 2 - y ^ 2 : ℤ) : ℚ) / ((2 * (x * y) : ℤ) : ℚ) := by push_cast; ring
    have hodd : (x ^ 2 - y ^ 2) % 2 = 1 := by
      have : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
      rw [this, Int.mul_emod, hp, show (x - y) % 2 = 1 by omega]; rfl
    have h2 : IsCoprime (x ^ 2 - y ^ 2) 2 := ⟨1, -((x ^ 2 - y ^ 2) / 2), by omega⟩
    rw [e, mul_one, Rat.num_div_eq_of_coprime (by positivity)
      (Int.isCoprime_iff_gcd_eq_one.mp (h2.mul_right hcs))]
  · obtain ⟨k, hk⟩ : (2 : ℤ) ∣ x ^ 2 - y ^ 2 := by
      have : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
      rw [this]; exact (show (2 : ℤ) ∣ x + y by omega).mul_right _
    have e : ((x : ℚ) ^ 2 - (y : ℚ) ^ 2) / (2 * x * y) = ((k : ℤ) : ℚ) / ((x * y : ℤ) : ℚ) := by
      have hq : (x : ℚ) ^ 2 - (y : ℚ) ^ 2 = 2 * k := by exact_mod_cast hk
      have : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
      have : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
      rw [hq]; push_cast; field_simp
    rw [hk] at hcs
    rw [e, Rat.num_div_eq_of_coprime (by positivity)
      (Int.isCoprime_iff_gcd_eq_one.mp hcs.of_mul_left_right), hk, mul_comm]

private def g (n : ℕ) : ℤ := if n % 3 = 0 then 2 else 1

private lemma a_mul (n : ℕ) : a n * g n = (conv n).1 ^ 2 - (conv n).2 ^ 2 := by
  obtain ⟨hu1, hu2, hp1, hp2, hr1, hr2, hdet, hum1, hum2, _, _, hp12, hr12⟩ := block_inv (n / 3)
  unfold a g conv
  split_ifs with h0 h1
  · refine num_eq hu1 hu2 ?_ (Or.inr ⟨rfl, hum1, hum2⟩)
    cases hm : n / 3 with
    | zero => exact ⟨1, 0, by norm_num [block]⟩
    | succ k =>
      dsimp [block, add]
      exact cop_det (a := (block k).2.2.1) (b := (block k).2.2.2) (m := k)
        (by linear_combination (block_inv k).2.2.2.2.2.2.1)
  · exact num_eq hp1 hp2 (cop_det hdet) (Or.inl ⟨rfl, hp12⟩)
  · exact num_eq hr1 hr2 (cop_det (a := (block (n / 3)).2.1.1) (b := (block (n / 3)).2.1.2)
      (m := n / 3 + 1) (by rw [pow_succ]; linear_combination -hdet)) (Or.inl ⟨rfl, hr12⟩)

private lemma sq_rec (X : ℕ → ℤ) (h : ∀ n, X (n + 6) = 6 * X (n + 3) + X n) (n : ℕ) :
    X (n + 9) ^ 2 = 37 * X (n + 6) ^ 2 + 37 * X (n + 3) ^ 2 - X n ^ 2 := by
  have e2 := h n
  have e3 : X (n + 9) = 37 * X (n + 3) + 6 * X n := by
    have := h (n + 3)
    rw [show n + 3 + 6 = n + 9 by omega, show n + 3 + 3 = n + 6 by omega] at this
    rw [this, e2]; ring
  rw [e3, e2]; ring

private lemma a_rec (n : ℕ) : a (n + 9) = 37 * a (n + 6) + 37 * a (n + 3) - a n := by
  have h1 := sq_rec (fun k => (conv k).1) (fun k => (conv_rec k).1) n
  have h2 := sq_rec (fun k => (conv k).2) (fun k => (conv_rec k).2) n
  have hg (k : ℕ) : g (n + 3 * k) = g n := by simp [g]
  have hpos : g n ≠ 0 := by unfold g; split_ifs <;> norm_num
  apply mul_right_cancel₀ hpos
  have e9 := a_mul (n + 9); rw [show n + 9 = n + 3 * 3 by omega, hg] at e9
  have e6 := a_mul (n + 6); rw [show n + 6 = n + 3 * 2 by omega, hg] at e6
  have e3 := a_mul (n + 3); rw [show n + 3 = n + 3 * 1 by omega, hg] at e3
  have e0 := a_mul n
  linear_combination e9 - 37 * e6 - 37 * e3 + e0 + h1 - h2

private lemma gf : ((1 - 37 * X ^ 3 - 37 * X ^ 6 + X ^ 9) * mk a : ℤ⟦X⟧) =
    -X * (X ^ 7 - X ^ 6 - 42 * X ^ 4 + 30 * X ^ 3 - 12 * X ^ 2 - 7 * X - 5) := by
  have hR : (-X * (X ^ 7 - X ^ 6 - 42 * X ^ 4 + 30 * X ^ 3 - 12 * X ^ 2 - 7 * X - 5) : ℤ⟦X⟧) =
      C 5 * X + C 7 * X ^ 2 + C 12 * X ^ 3 - C 30 * X ^ 4 + C 42 * X ^ 5 + X ^ 7 - X ^ 8 := by
    simp only [map_ofNat]; ring
  have hL : ((1 - 37 * X ^ 3 - 37 * X ^ 6 + X ^ 9) * mk a : ℤ⟦X⟧) =
      mk a - C 37 * (X ^ 3 * mk a) - C 37 * (X ^ 6 * mk a) + X ^ 9 * mk a := by
    simp only [map_ofNat]; ring
  rw [hR, hL]; ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow, coeff_X]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> decide +kernel
  · have e := a_rec (n - 9)
    rw [show n - 9 + 9 = n by omega, show n - 9 + 6 = n - 3 by omega,
      show n - 9 + 3 = n - 6 by omega] at e
    simp [h, show 3 ≤ n by omega, show 6 ≤ n by omega,
      show ∀ k < 9, n ≠ k by omega]
    linarith only [e]

theorem OMA.solution : type_of% @OMA.S_oeis_a195557.main := ⟨a_rec, gf⟩
