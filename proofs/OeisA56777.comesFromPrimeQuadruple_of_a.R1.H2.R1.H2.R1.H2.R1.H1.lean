import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1

/-!
# Proof of OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H2.R1.H2.R1.H1

For distinct primes `r, s` with `r % 4 = 3`, `s % 8 = 3`, `1 ≤ j`, and `d % 4 = 1`, the range
`306 < r ^ (2 * j) * s ^ d ≤ 606` restricts `r ^ (2 * j) * s ^ d` to `{363, 387, 531, 539, 603}`,
giving `u ∈ {357, 381, 525, 533, 597}`. None of these five values satisfies
`φ(u + 6) = φ(u) + 12`, proved directly via `Nat.totient_mul`, `Nat.totient_prime`, and
`Nat.totient_prime_pow`.
-/

namespace OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1_H1

private lemma totient_sq_prime {p : ℕ} (hp : p.Prime) : (p ^ 2).totient = p * (p - 1) := by
  simpa using Nat.totient_prime_pow hp (by norm_num : 0 < 2)

private lemma prod_mem_five {r s j d : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) (hr4 : r % 4 = 3) (hs8 : s % 8 = 3)
    (hj : 1 ≤ j) (hd4 : d % 4 = 1) (hgt : 306 < r ^ (2 * j) * s ^ d)
    (hle : r ^ (2 * j) * s ^ d ≤ 606) :
    r ^ (2 * j) * s ^ d = 363 ∨ r ^ (2 * j) * s ^ d = 387 ∨
    r ^ (2 * j) * s ^ d = 531 ∨ r ^ (2 * j) * s ^ d = 539 ∨
    r ^ (2 * j) * s ^ d = 603 := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hs3 : 3 ≤ s := by have := hs.two_le; omega
  have hd1 : 1 ≤ d := by omega
  have hr2_le : r ^ 2 ≤ r ^ (2 * j) := Nat.pow_le_pow_right (by omega) (by omega)
  have hs1_le : s ≤ s ^ d := by
    calc
      s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ d := Nat.pow_le_pow_right (by omega) hd1
  have hprod_le : r ^ 2 * s ≤ 606 := le_trans (Nat.mul_le_mul hr2_le hs1_le) hle
  have hj1 : j = 1 := by
    by_contra h
    have h2 : 2 ≤ j := by omega
    have hr4_le : r ^ 4 ≤ r ^ (2 * j) := Nat.pow_le_pow_right (by omega) (by omega)
    have hbound : r ^ 4 * s ≤ 606 := le_trans (Nat.mul_le_mul hr4_le hs1_le) hle
    by_cases hr3eq : r = 3
    · subst hr3eq
      have hs11 : 11 ≤ s := by omega
      nlinarith
    · have hr7 : 7 ≤ r := by omega
      have h74 : 7 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hr7 4
      have h74s : 7 ^ 4 * 3 ≤ r ^ 4 * s := Nat.mul_le_mul h74 hs3
      omega
  have hd_eq : d = 1 := by
    by_contra h
    have h5 : 5 ≤ d := by omega
    have hs5_le : s ^ 5 ≤ s ^ d := Nat.pow_le_pow_right (by omega) h5
    have hbound : r ^ 2 * s ^ 5 ≤ 606 := le_trans (Nat.mul_le_mul hr2_le hs5_le) hle
    by_cases hr3eq : r = 3
    · subst hr3eq
      have hs11 : 11 ≤ s := by omega
      have h115 : 11 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left hs11 5
      nlinarith
    · have hr7 : 7 ≤ r := by omega
      have h35 : 3 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left hs3 5
      nlinarith
  subst hj1; subst hd_eq
  simp only [mul_one, pow_one] at hgt hle ⊢
  have hr_le14 : r ≤ 14 := by
    by_contra h
    have : 15 ≤ r := by omega
    nlinarith
  have hr_cases : r = 3 ∨ r = 7 ∨ r = 11 := by omega
  rcases hr_cases with rfl | rfl | rfl
  · have hs_le67 : s ≤ 67 := by nlinarith
    have hs_cases :
        s = 11 ∨ s = 19 ∨ s = 27 ∨ s = 35 ∨ s = 43 ∨ s = 51 ∨ s = 59 ∨ s = 67 := by omega
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at hgt
    · norm_num at hgt
    · exact absurd hs (by norm_num)
    · exact absurd hs (by norm_num)
    · right; left; norm_num
    · exact absurd hs (by norm_num)
    · right; right; left; norm_num
    · right; right; right; right; norm_num
  · have hs_le12 : s ≤ 12 := by nlinarith
    have hs_cases : s = 3 ∨ s = 11 := by omega
    rcases hs_cases with rfl | rfl
    · norm_num at hgt
    · right; right; right; left; norm_num
  · have hs_le5 : s ≤ 5 := by nlinarith
    have hs_eq : s = 3 := by omega
    subst hs_eq
    left; norm_num

private theorem main_proof :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u r s j d hu300 hu600 _hodd _hu1 hr hs hne hr4 hs8 hj hd4 heq htot _hsig _hcard
  have hmem := prod_mem_five hr hs hne hr4 hs8 hj hd4 (by omega) (by omega)
  have hu_cases : u = 357 ∨ u = 381 ∨ u = 525 ∨ u = 533 ∨ u = 597 := by omega
  rcases hu_cases with rfl | rfl | rfl | rfl | rfl
  · rw [show (357 : ℕ) + 6 = 3 * 11 ^ 2 by norm_num,
        show (357 : ℕ) = 3 * (7 * 17) by norm_num,
        Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_mul (by norm_num),
        Nat.totient_prime (by norm_num), totient_sq_prime (by norm_num),
        Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)] at htot
    norm_num at htot
  · rw [show (381 : ℕ) + 6 = 3 ^ 2 * 43 by norm_num,
        show (381 : ℕ) = 3 * 127 by norm_num,
        Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        totient_sq_prime (by norm_num), Nat.totient_prime (by norm_num),
        Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)] at htot
    norm_num at htot
  · rw [show (525 : ℕ) + 6 = 3 ^ 2 * 59 by norm_num,
        show (525 : ℕ) = 3 * (5 ^ 2 * 7) by norm_num,
        Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_mul (by norm_num),
        totient_sq_prime (by norm_num), Nat.totient_prime (by norm_num),
        Nat.totient_prime (by norm_num), totient_sq_prime (by norm_num),
        Nat.totient_prime (by norm_num)] at htot
    norm_num at htot
  · rw [show (533 : ℕ) + 6 = 7 ^ 2 * 11 by norm_num,
        show (533 : ℕ) = 13 * 41 by norm_num,
        Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        totient_sq_prime (by norm_num), Nat.totient_prime (by norm_num),
        Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)] at htot
    norm_num at htot
  · rw [show (597 : ℕ) + 6 = 3 ^ 2 * 67 by norm_num,
        show (597 : ℕ) = 3 * 199 by norm_num,
        Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        totient_sq_prime (by norm_num), Nat.totient_prime (by norm_num),
        Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)] at htot
    norm_num at htot

end OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1_H1.main_proof
