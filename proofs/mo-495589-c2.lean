import OMAStatements.S_mo_495589_c2

namespace OMA.P_mo_495589_c2

open OMA.S_mo_495589_c2

/-- Natural-number step numerator `a + a^k = a * (a^(k-1) + 1)`. -/
private def stepNum (k a : ℕ) : ℕ := a + a ^ k

private lemma stepNum_eq_mul (k a : ℕ) (hk : 1 ≤ k) :
    stepNum k a = a * (a ^ (k - 1) + 1) := by
  dsimp [stepNum]
  cases k with
  | zero => omega
  | succ m => simp [pow_succ]; ring

private lemma two_dvd_stepNum (k a : ℕ) (hk : 1 ≤ k) : 2 ∣ stepNum k a := by
  rw [stepNum_eq_mul k a hk]
  rcases Nat.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * ((t + t) ^ (k - 1) + 1), by ring⟩
  · cases k with
    | zero => omega
    | succ m =>
      have hodd : Odd ((2 * t + 1) ^ m) := Odd.pow ⟨t, rfl⟩
      rcases hodd with ⟨s, hs⟩
      exact ⟨(2 * t + 1) * (s + 1), by rw [Nat.add_sub_cancel, hs]; ring⟩

private lemma int_cast_den (n : ℕ) : ((n : ℚ)).den = 1 := Rat.den_natCast n

private lemma rat_den_eq_one_iff_dvd (a d : ℕ) (hd : 0 < d) :
    (((a : ℚ) / (d : ℚ)).den = 1) ↔ d ∣ a := by
  constructor
  · intro h
    have hq : ((a : ℚ) / (d : ℚ)) = (((a : ℚ) / (d : ℚ)).num : ℚ) := by
      have := Rat.num_div_den ((a : ℚ) / (d : ℚ))
      rw [h] at this; simpa using this.symm
    have hmul : (a : ℚ) = (d : ℚ) * (((a : ℚ) / (d : ℚ)).num : ℚ) := by
      have hd0 : (d : ℚ) ≠ 0 := by positivity
      field_simp [hd0] at hq; linarith
    have hmulZ : (a : ℤ) = (d : ℤ) * ((a : ℚ) / (d : ℚ)).num := by exact_mod_cast hmul
    have hdvdZ : (d : ℤ) ∣ (a : ℤ) := ⟨_, hmulZ⟩
    exact_mod_cast hdvdZ
  · rintro ⟨q, rfl⟩
    have hd0 : (d : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hd0]
    exact Rat.den_natCast q

/-- For `k ≥ 1`, `w_1, w_2, w_3, w_4` are explicitly integer values `u1, u2, u3, u4` whenever `3 ∣ stepNum k u2`. -/
private lemma step_rat (k n u : ℕ) :
    ((n + 1 : ℚ) * ((u : ℚ) + (u : ℚ) ^ k) / (n + 2 : ℚ)) =
      (((n + 1) * stepNum k u : ℕ) : ℚ) / ((n + 2 : ℕ) : ℚ) := by
  dsimp [stepNum]; push_cast; rfl

/-- Reduction of `a^k mod p` for prime `p` and `k ≥ 1` (`a^k ≡ a^r` if `k ≡ r mod (p-1)` and `r ≥ 1`). -/
private lemma pow_mod_three (a k : ℕ) (hk : 1 ≤ k) :
    a ^ k % 3 = a ^ (if k % 2 = 1 then 1 else 2) % 3 := by
  have hdec3 : ∀ x : Fin 3, x.val ^ 3 % 3 = x.val % 3 := by decide
  have hper : ∀ m : ℕ, 1 ≤ m → a ^ (m + 2) % 3 = a ^ m % 3 := fun m hm => by
    have h3 : a ^ 3 % 3 = a % 3 := by
      rw [Nat.pow_mod]
      simpa using hdec3 ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩
    have heq : a ^ (m + 2) = a ^ (m - 1) * a ^ 3 := by
      rw [← pow_add, show m - 1 + 3 = m + 2 by omega]
    have heq2 : a ^ m = a ^ (m - 1) * a := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    rw [heq, heq2, Nat.mul_mod, h3, ← Nat.mul_mod]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hle : k ≤ 2
    · interval_cases k <;> simp
    · have h1 := hper (k - 2) (by omega)
      rw [show k - 2 + 2 = k by omega] at h1
      rw [h1, ih (k - 2) (by omega) (by omega), show (k - 2) % 2 = k % 2 by omega]

private lemma pow_mod_five (a k : ℕ) (hk : 1 ≤ k) :
    a ^ k % 5 = a ^ (if k % 4 = 0 then 4 else k % 4) % 5 := by
  have hdec5 : ∀ x : Fin 5, x.val ^ 5 % 5 = x.val % 5 := by decide
  have hper : ∀ m : ℕ, 1 ≤ m → a ^ (m + 4) % 5 = a ^ m % 5 := fun m hm => by
    have h5 : a ^ 5 % 5 = a % 5 := by
      rw [Nat.pow_mod]
      simpa using hdec5 ⟨a % 5, Nat.mod_lt _ (by norm_num)⟩
    have heq : a ^ (m + 4) = a ^ (m - 1) * a ^ 5 := by
      rw [← pow_add, show m - 1 + 5 = m + 4 by omega]
    have heq2 : a ^ m = a ^ (m - 1) * a := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    rw [heq, heq2, Nat.mul_mod, h5, ← Nat.mul_mod]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hle : k ≤ 4
    · interval_cases k <;> simp
    · have h1 := hper (k - 4) (by omega)
      rw [show k - 4 + 4 = k by omega] at h1
      rw [h1, ih (k - 4) (by omega) (by omega), show (k - 4) % 4 = k % 4 by omega]

private lemma stepNum_mod_three (k r a : ℕ) (hk : 1 ≤ k) (hr : r = if k % 2 = 1 then 1 else 2) :
    stepNum k a % 3 = ((a % 3) + (a % 3) ^ r) % 3 := by
  dsimp [stepNum]
  calc (a + a ^ k) % 3 = (a % 3 + a ^ k % 3) % 3 := Nat.add_mod _ _ _
    _ = (a % 3 + (a % 3) ^ r % 3) % 3 := by rw [pow_mod_three a k hk, ← hr, Nat.pow_mod]
    _ = (a % 3 % 3 + (a % 3) ^ r % 3) % 3 := by rw [Nat.mod_mod]
    _ = (a % 3 + (a % 3) ^ r) % 3 := (Nat.add_mod _ _ _).symm

private lemma stepNum_mod_five (k r a : ℕ) (hk : 1 ≤ k) (hr : r = if k % 4 = 0 then 4 else k % 4) :
    stepNum k a % 5 = ((a % 5) + (a % 5) ^ r) % 5 := by
  dsimp [stepNum]
  calc (a + a ^ k) % 5 = (a % 5 + a ^ k % 5) % 5 := Nat.add_mod _ _ _
    _ = (a % 5 + (a % 5) ^ r % 5) % 5 := by rw [pow_mod_five a k hk, ← hr, Nat.pow_mod]
    _ = (a % 5 % 5 + (a % 5) ^ r % 5) % 5 := by rw [Nat.mod_mod]
    _ = (a % 5 + (a % 5) ^ r) % 5 := (Nat.add_mod _ _ _).symm

private lemma f3_cond_dec :
    ∀ (k4 : Fin 4) (l15 : Fin 15),
      let r3 := if k4.val % 2 = 1 then 1 else 2
      let u1 := l15.val % 3
      let u2 := (2 * (u1 + u1 ^ r3)) % 3
      let fail3 := (2 * (u2 + u2 ^ r3)) % 3 ≠ 0
      fail3 ↔ (k4.val % 2 = 1 ∧ (l15.val % 3 = 1 ∨ l15.val % 3 = 2)) ∨ (k4.val % 2 = 0 ∧ l15.val % 3 = 1) := by
  decide

private lemma f5_cond_dec :
    ∀ (k4 : Fin 4) (l15 : Fin 15),
      let r3 := if k4.val % 2 = 1 then 1 else 2
      let r5 := if k4.val % 4 = 0 then 4 else k4.val % 4
      let u1_3 := l15.val % 3
      let u2_3 := (2 * (u1_3 + u1_3 ^ r3)) % 3
      let fail3 := (2 * (u2_3 + u2_3 ^ r3)) % 3 ≠ 0
      let u1_5 := l15.val % 5
      let u2_5 := (3 * (u1_5 + u1_5 ^ r5)) % 5
      let u3_5 := (2 * (2 * (u2_5 + u2_5 ^ r5))) % 5
      let u4_5 := (4 * (3 * (u3_5 + u3_5 ^ r5))) % 5
      let fail5 := (4 * (u4_5 + u4_5 ^ r5)) % 5 ≠ 0
      (¬ fail3 ∧ fail5) ↔
        (k4.val % 4 = 1 ∧ (l15.val % 15 = 3 ∨ l15.val % 15 = 6 ∨ l15.val % 15 = 9 ∨ l15.val % 15 = 12)) ∨
        (k4.val % 4 = 0 ∧ (l15.val % 15 = 3 ∨ l15.val % 15 = 6 ∨ l15.val % 15 = 8 ∨ l15.val % 15 = 11)) := by
  decide

private lemma conj1 (k l : ℕ) (hk : 1 ≤ k) :
    (firstFailure k l 3 ↔
      (k % 2 = 1 ∧ (l % 3 = 1 ∨ l % 3 = 2)) ∨ (k % 2 = 0 ∧ l % 3 = 1)) ∧
    (firstFailure k l 5 ↔
      (k % 4 = 1 ∧ (l % 15 = 3 ∨ l % 15 = 6 ∨ l % 15 = 9 ∨ l % 15 = 12)) ∨
      (k % 4 = 0 ∧ (l % 15 = 3 ∨ l % 15 = 6 ∨ l % 15 = 8 ∨ l % 15 = 11))) := by
  have h0 : weighted k l 0 = (l : ℚ) := rfl
  have hden0 : (weighted k l 0).den = 1 := Rat.den_natCast l
  have hd2 : 2 ∣ stepNum k l := two_dvd_stepNum k l hk
  let u2 : ℕ := stepNum k l / 2
  have hu2_eq : 2 * u2 = stepNum k l := Nat.mul_div_cancel' hd2
  have h1 : weighted k l 1 = (u2 : ℚ) := by
    change (0 + 1 : ℚ) * (weighted k l 0 + weighted k l 0 ^ k) / (0 + 2 : ℚ) = (u2 : ℚ)
    rw [h0, show (0 + 1 : ℚ) = 1 by norm_num, show (0 + 2 : ℚ) = 2 by norm_num, one_mul]
    have : (l : ℚ) + (l : ℚ) ^ k = (2 : ℚ) * (u2 : ℚ) := by
      have : (stepNum k l : ℚ) = (2 : ℚ) * (u2 : ℚ) := by exact_mod_cast hu2_eq.symm
      dsimp [stepNum] at this; push_cast at this; linarith
    rw [this]; ring
  have hden1 : (weighted k l 1).den = 1 := by rw [h1]; exact Rat.den_natCast u2
  have h2_eq : weighted k l 2 = ((2 * stepNum k u2 : ℕ) : ℚ) / (3 : ℚ) := by
    change ((1 + 1 : ℚ) * (weighted k l 1 + weighted k l 1 ^ k) / (1 + 2 : ℚ)) = _
    rw [h1]; dsimp [stepNum]; push_cast; ring
  have hden2_iff : (weighted k l 2).den = 1 ↔ 3 ∣ 2 * stepNum k u2 := by
    rw [h2_eq]; exact rat_den_eq_one_iff_dvd (2 * stepNum k u2) 3 (by norm_num)
  let r3 := if k % 2 = 1 then 1 else 2
  let r5 := if k % 4 = 0 then 4 else k % 4
  have hr3_eq : (if (k % 4) % 2 = 1 then 1 else 2) = r3 := by
    dsimp [r3]; rw [Nat.mod_mod_of_dvd k (by norm_num : 2 ∣ 4)]
  have hr5_eq : (if (k % 4) % 4 = 0 then 4 else (k % 4) % 4) = r5 := by
    dsimp [r5]; simp
  have hu1_3 : (l % 15) % 3 = l % 3 := by omega
  have hu2_3 : u2 % 3 = (2 * ((l % 3) + (l % 3) ^ r3)) % 3 := by
    have hmod := congrArg (· % 3) hu2_eq
    have hsn := stepNum_mod_three k r3 l hk rfl
    have h2 : (2 * (2 * u2)) % 3 = u2 % 3 := by omega
    rw [← h2, Nat.mul_mod, hmod, hsn, ← Nat.mul_mod]
  have hsn2_3 : (2 * stepNum k u2) % 3 =
      (2 * ((2 * ((l % 3) + (l % 3) ^ r3)) % 3 + ((2 * ((l % 3) + (l % 3) ^ r3)) % 3) ^ r3)) % 3 := by
    rw [Nat.mul_mod, stepNum_mod_three k r3 u2 hk rfl, hu2_3, ← Nat.mul_mod]
  have hff3_iff : firstFailure k l 3 ↔ (2 * stepNum k u2) % 3 ≠ 0 := by
    constructor
    · rintro ⟨_, hne, _⟩
      intro h0m; exact hne (hden2_iff.mpr (Nat.dvd_of_mod_eq_zero h0m))
    · intro hnm
      refine ⟨by omega, fun h1d => hnm (Nat.mod_eq_zero_of_dvd (hden2_iff.mp h1d)), fun j hj1 hj2 => ?_⟩
      interval_cases j
      · exact hden0
      · exact hden1
  have hpart1 : firstFailure k l 3 ↔
      (k % 2 = 1 ∧ (l % 3 = 1 ∨ l % 3 = 2)) ∨ (k % 2 = 0 ∧ l % 3 = 1) := by
    have hd := f3_cond_dec ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩ ⟨l % 15, Nat.mod_lt _ (by norm_num)⟩
    dsimp only at hd
    rw [hr3_eq, hu1_3] at hd
    rw [hff3_iff, hsn2_3]
    refine hd.trans ?_
    rw [show (k % 4) % 2 = k % 2 by omega]
  refine ⟨hpart1, ?_⟩
  -- Part 2: firstFailure k l 5
  -- Clean exact computation of u2, u3, u4 mod 5:
  have hu2_5 : u2 % 5 = (3 * ((l % 5) + (l % 5) ^ r5)) % 5 := by
    have hmod := congrArg (· % 5) hu2_eq
    have hsn := stepNum_mod_five k r5 l hk rfl
    have h3 : (3 * (2 * u2)) % 5 = u2 % 5 := by omega
    rw [← h3, Nat.mul_mod, hmod, hsn, ← Nat.mul_mod]
  have hd_cond5 :
      (¬ firstFailure k l 3 ∧
        let u2_5 := (3 * ((l % 5) + (l % 5) ^ r5)) % 5
        let u3_5 := (2 * (2 * (u2_5 + u2_5 ^ r5))) % 5
        let u4_5 := (4 * (3 * (u3_5 + u3_5 ^ r5))) % 5
        (4 * (u4_5 + u4_5 ^ r5)) % 5 ≠ 0) ↔
      (k % 4 = 1 ∧ (l % 15 = 3 ∨ l % 15 = 6 ∨ l % 15 = 9 ∨ l % 15 = 12)) ∨
      (k % 4 = 0 ∧ (l % 15 = 3 ∨ l % 15 = 6 ∨ l % 15 = 8 ∨ l % 15 = 11)) := by
    have hd := f5_cond_dec ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩ ⟨l % 15, Nat.mod_lt _ (by norm_num)⟩
    dsimp only at hd
    rw [hr3_eq, hr5_eq, hu1_3, show (l % 15) % 5 = l % 5 by omega,
        Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 4), Nat.mod_mod_of_dvd _ (by norm_num : 15 ∣ 15)] at hd
    have hnf3 : ¬ firstFailure k l 3 ↔ ¬ (2 * ((2 * (l % 3 + (l % 3) ^ r3)) % 3 + ((2 * (l % 3 + (l % 3) ^ r3)) % 3) ^ r3)) % 3 ≠ 0 := by
      rw [hff3_iff, hsn2_3]
    rw [hnf3]
    exact hd
  rw [← hd_cond5]
  by_cases hd3 : 3 ∣ 2 * stepNum k u2
  · have hnf3 : ¬ firstFailure k l 3 := by
      rw [hff3_iff]; intro hnm; exact hnm (Nat.mod_eq_zero_of_dvd hd3)
    let u3 : ℕ := 2 * stepNum k u2 / 3
    have hu3_eq : 3 * u3 = 2 * stepNum k u2 := Nat.mul_div_cancel' hd3
    have h2 : weighted k l 2 = (u3 : ℚ) := by
      rw [h2_eq]
      have : ((2 * stepNum k u2 : ℕ) : ℚ) = (3 : ℚ) * (u3 : ℚ) := by exact_mod_cast hu3_eq.symm
      rw [this]; ring
    have hden2 : (weighted k l 2).den = 1 := by rw [h2]; exact Rat.den_natCast u3
    have h4_dvd_u3 : 4 ∣ 3 * stepNum k u3 := by
      have hd2' : 2 ∣ stepNum k u2 := two_dvd_stepNum k u2 hk
      have h4_mul : 4 ∣ 2 * stepNum k u2 := by rcases hd2' with ⟨t, ht⟩; exact ⟨t, by omega⟩
      have h4_u3 : 4 ∣ u3 := by
        rw [← hu3_eq] at h4_mul
        exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 4 3)) h4_mul
      rcases h4_u3 with ⟨t, ht⟩
      rw [stepNum_eq_mul k u3 hk, ht]
      exact ⟨3 * t * ((4 * t) ^ (k - 1) + 1), by ring⟩
    let u4 : ℕ := 3 * stepNum k u3 / 4
    have hu4_eq : 4 * u4 = 3 * stepNum k u3 := Nat.mul_div_cancel' h4_dvd_u3
    have h3 : weighted k l 3 = (u4 : ℚ) := by
      change ((2 + 1 : ℚ) * (weighted k l 2 + weighted k l 2 ^ k) / (2 + 2 : ℚ)) = (u4 : ℚ)
      rw [h2]
      have : ((3 * stepNum k u3 : ℕ) : ℚ) = (4 : ℚ) * (u4 : ℚ) := by exact_mod_cast hu4_eq.symm
      dsimp [stepNum] at this; push_cast at this
      rw [show (2 + 1 : ℚ) * ((u3 : ℚ) + (u3 : ℚ) ^ k) = 3 * ((u3 : ℚ) + (u3 : ℚ) ^ k) by ring,
          this, show (2 + 2 : ℚ) = 4 by norm_num]
      ring
    have hden3 : (weighted k l 3).den = 1 := by rw [h3]; exact Rat.den_natCast u4
    have h4_eq : weighted k l 4 = ((4 * stepNum k u4 : ℕ) : ℚ) / (5 : ℚ) := by
      change ((3 + 1 : ℚ) * (weighted k l 3 + weighted k l 3 ^ k) / (3 + 2 : ℚ)) = _
      rw [h3]; dsimp [stepNum]; push_cast; ring
    have hden4_iff : (weighted k l 4).den = 1 ↔ 5 ∣ 4 * stepNum k u4 := by
      rw [h4_eq]; exact rat_den_eq_one_iff_dvd (4 * stepNum k u4) 5 (by norm_num)
    have hinv3 : ∀ (a b c : ℕ), (3 * a) % 5 = (2 * b) % 5 → b % 5 = c % 5 → a % 5 = (2 * (2 * c)) % 5 := by
      intro a b c h1 h2; omega
    have hinv4 : ∀ (a b c : ℕ), (4 * a) % 5 = (3 * b) % 5 → b % 5 = c % 5 → a % 5 = (4 * (3 * c)) % 5 := by
      intro a b c h1 h2; omega
    have hu3_5 : u3 % 5 = (2 * (2 * (u2 % 5 + (u2 % 5) ^ r5))) % 5 :=
      hinv3 u3 (stepNum k u2) (u2 % 5 + (u2 % 5) ^ r5) (congrArg (· % 5) hu3_eq) (stepNum_mod_five k r5 u2 hk rfl)
    have hu4_5 : u4 % 5 = (4 * (3 * (u3 % 5 + (u3 % 5) ^ r5))) % 5 :=
      hinv4 u4 (stepNum k u3) (u3 % 5 + (u3 % 5) ^ r5) (congrArg (· % 5) hu4_eq) (stepNum_mod_five k r5 u3 hk rfl)
    have hsn4_eq : (4 * stepNum k u4) % 5 =
        (4 * ((4 * (3 * ((2 * (2 * ((3 * (l % 5 + (l % 5) ^ r5)) % 5 + ((3 * (l % 5 + (l % 5) ^ r5)) % 5) ^ r5))) % 5 +
          ((2 * (2 * ((3 * (l % 5 + (l % 5) ^ r5)) % 5 + ((3 * (l % 5 + (l % 5) ^ r5)) % 5) ^ r5))) % 5) ^ r5))) % 5 +
          ((4 * (3 * ((2 * (2 * ((3 * (l % 5 + (l % 5) ^ r5)) % 5 + ((3 * (l % 5 + (l % 5) ^ r5)) % 5) ^ r5))) % 5 +
          ((2 * (2 * ((3 * (l % 5 + (l % 5) ^ r5)) % 5 + ((3 * (l % 5 + (l % 5) ^ r5)) % 5) ^ r5))) % 5) ^ r5))) % 5) ^ r5)) % 5 := by
      rw [Nat.mul_mod, stepNum_mod_five k r5 u4 hk rfl, ← Nat.mul_mod, hu4_5, hu3_5, hu2_5]
    dsimp only
    rw [← hsn4_eq]
    have hnf3' : ¬ firstFailure k l 3 := hnf3
    simp only [hnf3', not_false_eq_true, true_and]
    constructor
    · rintro ⟨_, hne, _⟩ h0m; exact hne (hden4_iff.mpr (Nat.dvd_of_mod_eq_zero h0m))
    · intro hnm
      refine ⟨by omega, fun h1d => hnm (Nat.mod_eq_zero_of_dvd (hden4_iff.mp h1d)), fun j hj1 hj2 => ?_⟩
      interval_cases j
      · exact hden0
      · exact hden1
      · exact hden2
      · exact hden3
  · have hf3 : firstFailure k l 3 := by
      refine ⟨by omega, fun h1d => hd3 (hden2_iff.mp h1d), fun j hj1 hj2 => ?_⟩
      interval_cases j
      · exact hden0
      · exact hden1
    simp only [hf3, not_true_eq_false, false_and, iff_false]
    rintro ⟨_, _, hall⟩
    exact hf3.2.1 (hall 3 (by omega) (by omega))

private lemma weighted_one (l j : ℕ) :
    weighted 1 l j = ((2 ^ j * l : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) := by
  induction j with
  | zero => simp [weighted]
  | succ j ih =>
    change ((j + 1 : ℚ) * (weighted 1 l j + weighted 1 l j ^ 1) / (j + 2 : ℚ)) = _
    rw [ih, pow_one]
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hj2 : ((j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast [pow_succ] at hj1 hj2 ⊢
    field_simp [hj1, hj2]; ring

private lemma conj2 (B : ℕ) :
    ∃ k l n : ℕ, 1 ≤ k ∧ 2 ≤ l ∧ B < n ∧ firstFailure k l n := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max B 2 + 1)
  have hp_gtB : B < p := by omega
  have hp_ge3 : 3 ≤ p := by omega
  refine ⟨1, (p - 1).factorial, p, le_rfl, ?_, hp_gtB, ?_⟩
  · have : 2 ≤ p - 1 := by omega
    calc 2 = Nat.factorial 2 := by norm_num
      _ ≤ Nat.factorial (p - 1) := Nat.factorial_le this
  · refine ⟨by omega, ?_, ?_⟩
    · rw [weighted_one, show p - 1 + 1 = p by omega]
      intro hd1
      have hdvd : p ∣ 2 ^ (p - 1) * (p - 1).factorial :=
        (rat_den_eq_one_iff_dvd _ _ hp_prime.pos).mp hd1
      rcases hp_prime.dvd_mul.mp hdvd with h2 | hf
      · have h2' : p ∣ 2 := hp_prime.dvd_of_dvd_pow h2
        have := Nat.le_of_dvd (by norm_num) h2'; omega
      · have hle : p ≤ p - 1 := hp_prime.dvd_factorial.mp hf
        omega
    · intro j hj1 hjp
      rw [weighted_one, show j - 1 + 1 = j by omega]
      refine (rat_den_eq_one_iff_dvd _ _ hj1).mpr ?_
      exact dvd_mul_of_dvd_right (Nat.dvd_factorial hj1 (by omega)) _

end OMA.P_mo_495589_c2

open OMA.P_mo_495589_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_495589_c2.main :=
  ⟨fun k l hk _ => conj1 k l hk, conj2⟩
