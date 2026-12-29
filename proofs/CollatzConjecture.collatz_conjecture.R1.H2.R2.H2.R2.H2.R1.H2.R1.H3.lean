import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1

/-!
For 41 * v <= 2 * u, write 2 * u = 41 * v + k with k >= 0.
Then 2 * (1054 * u + 3647 * v) = 50508 * v + 1054 * k and
2 * (665 * u + 2301 * v) = 31867 * v + 665 * k.
Using 50508 = 47 * 1054 + 2 * 485 and 31867 = 47 * 665 + 2 * 306 together with
tight rational comparisons for 2^1054 / 3^665 and 2^485 / 3^306 gives
2^(bs.sum + 1) < 3^(bs.length + 1), making the right-hand side strictly negative
while the folded numerator is always nonnegative.
-/

private lemma foldr_nonneg (l : List ℕ) :
    0 ≤ (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2))
      ((0 : ℕ), (0 : ℤ)) l).2 := by
  induction l with
  | nil => norm_num
  | cons b bs ih =>
    dsimp only [List.foldr_cons]
    have h3 : (0 : ℤ) ≤ (3 : ℤ) ^ (List.foldr
        (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) (0, 0) bs).1 := by
      positivity
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ b := by positivity
    nlinarith

private lemma pow_base_1054 : 10 ^ 7 * 2 ^ 1054 < 9999564 * 3 ^ 665 := by
  have h1 : 10 ^ 8 * 2 ^ 211 < 114868833 * 3 ^ 133 := by norm_num
  have h2 : (10 ^ 8) ^ 5 * (2 ^ 211) ^ 5 < 114868833 ^ 5 * (3 ^ 133) ^ 5 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left h1 (by decide)
  have h3 : 114868833 ^ 5 < 2 * 9999564 * 10 ^ 33 := by norm_num
  have h4 : (10 ^ 8) ^ 5 * (2 ^ 211) ^ 5 < (2 * 9999564 * 10 ^ 33) * (3 ^ 133) ^ 5 :=
    h2.trans (Nat.mul_lt_mul_of_pos_right h3 (by positivity))
  have hL : (10 ^ 8) ^ 5 * (2 ^ 211) ^ 5 = (2 * 10 ^ 33) * (10 ^ 7 * 2 ^ 1054) := by
    have hp : (2 : ℕ) ^ 1055 = (2 ^ 211) ^ 5 := by rw [← pow_mul]
    have h10 : (10 ^ 8) ^ 5 = 10 ^ 33 * 10 ^ 7 := by rw [← pow_mul, ← pow_add]
    rw [h10, ← hp, show 2 ^ 1055 = 2 * 2 ^ 1054 by rw [← pow_succ']]; ring
  have hR : (2 * 9999564 * 10 ^ 33) * (3 ^ 133) ^ 5 = (2 * 10 ^ 33) * (9999564 * 3 ^ 665) := by
    have hp : (3 : ℕ) ^ 665 = (3 ^ 133) ^ 5 := by rw [← pow_mul]
    rw [← hp]; ring
  rw [hL, hR] at h4
  exact (Nat.mul_lt_mul_left (by positivity : 0 < 2 * 10 ^ 33)).mp h4

private lemma pow_base_485 : 10 ^ 6 * 2 ^ 485 < 1001023 * 3 ^ 306 := by
  have h1 : 10 ^ 8 * 2 ^ 242 < 70746829 * 3 ^ 153 := by norm_num
  have h2 : (10 ^ 8) ^ 2 * (2 ^ 242) ^ 2 < 70746829 ^ 2 * (3 ^ 153) ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left h1 (by decide)
  have h3 : 2 * 70746829 ^ 2 < 1001023 * 10 ^ 10 := by norm_num
  have h4 : 10 ^ 10 * (10 ^ 6 * 2 ^ 485) = 2 * ((10 ^ 8) ^ 2 * (2 ^ 242) ^ 2) := by
    have hp : (2 : ℕ) ^ 484 = (2 ^ 242) ^ 2 := by rw [← pow_mul]
    have h10 : (10 ^ 8) ^ 2 = 10 ^ 10 * 10 ^ 6 := by rw [← pow_mul, ← pow_add]
    rw [h10, ← hp, show 2 ^ 485 = 2 * 2 ^ 484 by rw [← pow_succ']]; ring
  have h5 : 2 * ((10 ^ 8) ^ 2 * (2 ^ 242) ^ 2) < (2 * 70746829 ^ 2) * (3 ^ 153) ^ 2 := by
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 2)
  have h6 : (2 * 70746829 ^ 2) * (3 ^ 153) ^ 2 < (1001023 * 10 ^ 10) * (3 ^ 153) ^ 2 :=
    Nat.mul_lt_mul_of_pos_right h3 (by positivity)
  have hR : (1001023 * 10 ^ 10) * (3 ^ 153) ^ 2 = 10 ^ 10 * (1001023 * 3 ^ 306) := by
    have hp : (3 : ℕ) ^ 306 = (3 ^ 153) ^ 2 := by rw [← pow_mul]
    rw [← hp]; ring
  have h7 : 10 ^ 10 * (10 ^ 6 * 2 ^ 485) < 10 ^ 10 * (1001023 * 3 ^ 306) := by
    rw [h4, ← hR]
    exact h5.trans h6
  exact (Nat.mul_lt_mul_left (by positivity : 0 < 10 ^ 10)).mp h7

private lemma pow_coeff_50508 : 9999564 ^ 47 * 1001023 ^ 2 < (10 ^ 7) ^ 47 * (10 ^ 6) ^ 2 := by
  norm_num

private lemma pow_50508_lt : 2 ^ 50508 < 3 ^ 31867 := by
  have h1 : (10 ^ 7) ^ 47 * (2 ^ 1054) ^ 47 < 9999564 ^ 47 * (3 ^ 665) ^ 47 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left pow_base_1054 (by decide)
  have h2 : (10 ^ 6) ^ 2 * (2 ^ 485) ^ 2 < 1001023 ^ 2 * (3 ^ 306) ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left pow_base_485 (by decide)
  have hprod : ((10 ^ 7) ^ 47 * (10 ^ 6) ^ 2) * 2 ^ 50508 <
      (9999564 ^ 47 * 1001023 ^ 2) * 3 ^ 31867 := by
    have hL : ((10 ^ 7) ^ 47 * (10 ^ 6) ^ 2) * 2 ^ 50508 =
        ((10 ^ 7) ^ 47 * (2 ^ 1054) ^ 47) * ((10 ^ 6) ^ 2 * (2 ^ 485) ^ 2) := by
      have : (2 : ℕ) ^ 50508 = (2 ^ 1054) ^ 47 * (2 ^ 485) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      rw [this]; ring
    have hR : (9999564 ^ 47 * 1001023 ^ 2) * 3 ^ 31867 =
        (9999564 ^ 47 * (3 ^ 665) ^ 47) * (1001023 ^ 2 * (3 ^ 306) ^ 2) := by
      have : (3 : ℕ) ^ 31867 = (3 ^ 665) ^ 47 * (3 ^ 306) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      rw [this]; ring
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hle : (9999564 ^ 47 * 1001023 ^ 2) * 3 ^ 31867 <
      ((10 ^ 7) ^ 47 * (10 ^ 6) ^ 2) * 3 ^ 31867 :=
    Nat.mul_lt_mul_of_pos_right pow_coeff_50508 (by positivity)
  have hfin := hprod.trans hle
  exact (Nat.mul_lt_mul_left (by positivity : 0 < (10 ^ 7) ^ 47 * (10 ^ 6) ^ 2)).mp hfin

private lemma pow_1054_lt : 2 ^ 1054 < 3 ^ 665 := by
  have h : 9999564 * 3 ^ 665 < 10 ^ 7 * 3 ^ 665 :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact (Nat.mul_lt_mul_left (by positivity : 0 < 10 ^ 7)).mp (pow_base_1054.trans h)

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1.H3 := by
  intro u v _ hv _ hhigh bs hl hs _ x hx _ heq
  have h2u : ∃ k : ℕ, 2 * u = 41 * v + k := ⟨2 * u - 41 * v, by omega⟩
  obtain ⟨k, hk⟩ := h2u
  have hS2 : 2 * (bs.sum + 1) = 50508 * v + 1054 * k := by omega
  have hL2 : 2 * (bs.length + 1) = 31867 * v + 665 * k := by omega
  have hsq : (2 ^ (bs.sum + 1)) ^ 2 < (3 ^ (bs.length + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, show (bs.sum + 1) * 2 = 2 * (bs.sum + 1) by omega,
      show (bs.length + 1) * 2 = 2 * (bs.length + 1) by omega, hS2, hL2,
      pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.pow_lt_pow_left pow_50508_lt hv.ne')
      (Nat.pow_le_pow_left pow_1054_lt.le k)
      (by positivity)
  have hlt : 2 ^ (bs.sum + 1) < 3 ^ (bs.length + 1) := by
    by_contra hge
    have hle : 3 ^ (bs.length + 1) ≤ 2 ^ (bs.sum + 1) := by omega
    exact not_lt_of_ge (Nat.pow_le_pow_left hle 2) hsq
  have hltZ : (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1) < 0 := by
    have hcast : ((2 ^ (bs.sum + 1) : ℕ) : ℤ) < ((3 ^ (bs.length + 1) : ℕ) : ℤ) := by
      exact_mod_cast hlt
    push_cast at hcast
    linarith
  have hxpos : (0 : ℤ) < (x : ℤ) := by omega
  have hrhs : ((2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)) * (x : ℤ) < 0 :=
    mul_neg_of_neg_of_pos hltZ hxpos
  have hlhs := foldr_nonneg (bs ++ [1])
  linarith
