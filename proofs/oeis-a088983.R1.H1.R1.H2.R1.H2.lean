import OMAReductions.R_oeis_a088983_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1

/-- A prime divisible by a smaller prime r does not exist. -/
theorem j_no_prime {P r : ℕ} (hP : P.Prime) (hr : r.Prime) (h : P % r = 0) (hbig : r < P) :
    False := by
  have := (Nat.prime_dvd_prime_iff_eq hr hP).mp (Nat.dvd_of_mod_eq_zero h)
  omega

/-- A prime power divisible by a prime p is a power of p. -/
theorem j_pow_of_dvd {p M : ℕ} (hp : p.Prime) (hpp : IsPrimePow M) (hd : p ∣ M) :
    ∃ j, M = p ^ j := by
  obtain ⟨q, j, hq, -, rfl⟩ := (isPrimePow_nat_iff M).mp hpp
  have e : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨j, by rw [e]⟩

/-- Residues of a power through a period: a^d = 1 mod M gives a^k mod M = a^(k mod d) mod M. -/
theorem j_pmod {a M d : ℕ} (h : a ^ d ≡ 1 [MOD M]) (k : ℕ) : a ^ k % M = a ^ (k % d) % M :=
  R_oeis_a088983_R1_H1_R1_H2_R1.cyc h k

/-- Square obstruction: X^2 = 2^x*3^y + 1 with x, y ≥ 1 only for X = 5, 7, 17
(X = 2m+1, 4m(m+1) = 2^x*3^y, so m and m+1 are a power of 2 and a power of 3). -/
theorem j_nosq {X x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : X ^ 2 = 2 ^ x * 3 ^ y + 1) :
    X = 5 ∨ X = 7 ∨ X = 17 := by
  have h2M : 2 ∣ 2 ^ x * 3 ^ y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3M : 3 ∣ 2 ^ x * 3 ^ y := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ x * 3 ^ y := by positivity
  have hXo : X % 2 = 1 := by
    rcases Nat.even_or_odd X with ⟨k, hk⟩ | hk
    · subst hk
      have e : (k + k) ^ 2 = 4 * (k * k) := by ring
      omega
    · exact Nat.odd_iff.mp hk
  obtain ⟨m, rfl⟩ : ∃ m, X = 2 * m + 1 := ⟨X / 2, by omega⟩
  have hprod : 4 * (m * (m + 1)) = 2 ^ x * 3 ^ y := by
    have e : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hprod
    · exact h0
  have dm : m ∣ 2 ^ x * 3 ^ y := ⟨4 * (m + 1), by rw [← hprod]; ring⟩
  have dm1 : m + 1 ∣ 2 ^ x * 3 ^ y := ⟨4 * m, by rw [← hprod]; ring⟩
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | hk
  · obtain ⟨j, hj⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.odd_dvd_smooth dm1 (by omega)
    have hj1 : j ≠ 0 := by
      rintro rfl
      simp at hj
      omega
    have h3m1 : 3 ∣ m + 1 := by rw [hj]; exact dvd_pow_self 3 hj1
    obtain ⟨n, hn⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.not3_dvd_smooth dm (by omega)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp at hn
        omega
      · exact h0
    rcases R_oeis_a088983_R1_H1_R1_H2_R1.catalan_plus hn1 (by rw [← hn]; exact hj) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      norm_num at hn
      omega
    · right; right
      norm_num at hn
      omega
  · obtain ⟨j, hj⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.odd_dvd_smooth dm (Nat.odd_iff.mp hk)
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      simp at hj
      subst hj
      omega
    · have h3m : 3 ∣ m := by rw [hj]; exact dvd_pow_self 3 (by omega)
      obtain ⟨n, hn⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.not3_dvd_smooth dm1 (by omega)
      obtain ⟨-, rfl⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.catalan_minus hj0 (by rw [← hn, ← hj])
      right; left
      norm_num at hj
      omega

/-- Writing n = 5^u * 7^v when 5 and 7 divide n and ω(n) = 2. -/
theorem j_five_seven {n : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (hω : n.primeFactors.card = 2) : ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ n = 5 ^ u * 7 ^ v := by
  obtain ⟨u, w, hw5, hnw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 5 (by norm_num)
  have hu : u ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hnw
    exact hw5 (hnw ▸ h5)
  have hpp : IsPrimePow w :=
    R_oeis_a088983_R1_H1_R1_H2_R1.h4_cofactor Nat.prime_five hu hw5 (hnw ▸ hω)
  have h7w : 7 ∣ w :=
    (Nat.Coprime.pow_left u (by norm_num : Nat.Coprime 5 7)).symm.dvd_of_dvd_mul_left (hnw ▸ h7)
  obtain ⟨v, rfl⟩ := j_pow_of_dvd (by norm_num) hpp h7w
  have hv : v ≠ 0 := by
    rintro rfl
    norm_num at h7w
  exact ⟨u, v, hu, hv, hnw⟩

/-- S-unit, plus side: 5 and 7 cannot both divide 2^A*3^B + 1 (A ≥ 3, B ≥ 1) when ω = 2.
Mod 3 and mod 8 force both exponents even, and then a square contradicts `j_nosq`. -/
theorem j_sunit_plus {A B : ℕ} (hA : 3 ≤ A) (hB : 1 ≤ B) (h5 : 5 ∣ 2 ^ A * 3 ^ B + 1)
    (h7 : 7 ∣ 2 ^ A * 3 ^ B + 1) (hω : (2 ^ A * 3 ^ B + 1).primeFactors.card = 2) : False := by
  obtain ⟨u, v, hu, hv, he⟩ := j_five_seven (by omega) h5 h7 hω
  clear hω h5 h7
  have h8 : 8 ∣ 2 ^ A * 3 ^ B :=
    dvd_mul_of_dvd_left (by rw [show (8:ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hA) _
  have h3 : 3 ∣ 2 ^ A * 3 ^ B := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have m3 : 5 ^ u * 7 ^ v % 3 = 1 := by omega
  have m8 : 5 ^ u * 7 ^ v % 8 = 1 := by omega
  have c3 := j_pmod (a := 5) (M := 3) (d := 2) (by decide) u
  have c8 := j_pmod (a := 5) (M := 8) (d := 2) (by decide) u
  have d8 := j_pmod (a := 7) (M := 8) (d := 2) (by decide) v
  have d3 : 7 ^ v % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [Nat.mul_mod] at m3 m8
  have hu2 : u % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · exact h
    · rw [h] at c3
      rw [c3, d3] at m3
      norm_num at m3
  have hv2 : v % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · exact h
    · rw [h] at d8
      rw [hu2] at c8
      rw [c8, d8] at m8
      norm_num at m8
  obtain ⟨u', hu'⟩ : ∃ u', u = 2 * u' := ⟨u / 2, by omega⟩
  obtain ⟨v', hv'⟩ : ∃ v', v = 2 * v' := ⟨v / 2, by omega⟩
  have hsq : (5 ^ u' * 7 ^ v') ^ 2 = 2 ^ A * 3 ^ B + 1 := by
    rw [he, hu', hv']; ring
  have h35 : 35 ≤ 5 ^ u' * 7 ^ v' := by
    have a1 : 5 ≤ 5 ^ u' := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) (show 1 ≤ u' by omega)
    have a2 : 7 ≤ 7 ^ v' := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 7) (show 1 ≤ v' by omega)
    calc 35 = 5 * 7 := by norm_num
      _ ≤ 5 ^ u' * 7 ^ v' := Nat.mul_le_mul a1 a2
  rcases j_nosq (by omega) hB hsq with h | h | h <;> omega

/-- S-unit, minus side: 5 and 7 cannot both divide 2^A*3^B - 1 (A ≥ 3, B ≥ 1) when ω = 2
(mod 3 forces the exponent of 5 odd, and then the residue mod 8 is 5 or 3, never 7). -/
theorem j_sunit_minus {A B : ℕ} (hA : 3 ≤ A) (hB : 1 ≤ B) (h5 : 5 ∣ 2 ^ A * 3 ^ B - 1)
    (h7 : 7 ∣ 2 ^ A * 3 ^ B - 1) (hω : (2 ^ A * 3 ^ B - 1).primeFactors.card = 2) : False := by
  have h8 : 8 ∣ 2 ^ A * 3 ^ B :=
    dvd_mul_of_dvd_left (by rw [show (8:ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hA) _
  have h3 : 3 ∣ 2 ^ A * 3 ^ B := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ A * 3 ^ B := by positivity
  obtain ⟨u, v, hu, hv, he⟩ := j_five_seven (by omega) h5 h7 hω
  clear hω h5 h7
  have m3 : 5 ^ u * 7 ^ v % 3 = 2 := by omega
  have m8 : 5 ^ u * 7 ^ v % 8 = 7 := by omega
  have c3 := j_pmod (a := 5) (M := 3) (d := 2) (by decide) u
  have c8 := j_pmod (a := 5) (M := 8) (d := 2) (by decide) u
  have d8 := j_pmod (a := 7) (M := 8) (d := 2) (by decide) v
  have d3 : 7 ^ v % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [Nat.mul_mod] at m3 m8
  have hu2 : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · rw [h] at c3
      rw [c3, d3] at m3
      norm_num at m3
    · exact h
  rw [hu2] at c8
  rw [c8] at m8
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> rw [h] at d8 <;> rw [d8] at m8 <;> norm_num at m8

/-- Square split: for Y = 2^α*3^β (α, β ≥ 1) with ω(Y^2 - 1) = 2, a prime r dividing Y^2 - 1
is Y - 1 or Y + 1, or (Y, r) is (24, 5), (48, 7) or (288, 17). -/
theorem j_sq {α β r : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hr : r.Prime)
    (hd : r ∣ (2 ^ α * 3 ^ β) ^ 2 - 1) (hω : ((2 ^ α * 3 ^ β) ^ 2 - 1).primeFactors.card = 2) :
    2 ^ α * 3 ^ β = r + 1 ∨ 2 ^ α * 3 ^ β + 1 = r ∨ (2 ^ α * 3 ^ β = 24 ∧ r = 5) ∨
      (2 ^ α * 3 ^ β = 48 ∧ r = 7) ∨ (2 ^ α * 3 ^ β = 288 ∧ r = 17) := by
  have h2 : 2 ∣ 2 ^ α * 3 ^ β := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3 : 3 ∣ 2 ^ α * 3 ^ β := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ α * 3 ^ β := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ α * 3 ^ β = Z + 1 := ⟨2 ^ α * 3 ^ β - 1, by omega⟩
  have hZ5 : 5 ≤ Z := by omega
  have hfac : (2 ^ α * 3 ^ β) ^ 2 - 1 = Z * (Z + 2) := by
    rw [hZ]
    have e : (Z + 1) ^ 2 = Z * (Z + 2) + 1 := by ring
    omega
  have hcop : Nat.Coprime Z (Z + 2) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2'
    have hp2 : p ∣ 2 := (Nat.dvd_add_right h1).mp h2'
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst this
    omega
  rw [hfac] at hω hd
  obtain ⟨pp1, pp2⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.h4_split (by omega) (by omega) hcop hω
  have pZ : Z.Prime := by
    have e : Z = 2 ^ α * 3 ^ β - 1 := by omega
    rw [e] at pp1 ⊢
    exact R_oeis_a088983_R1_H1_R1_H2_R1.pp_minus hα hβ pp1
  have pZ2 : (Z + 2).Prime ∨ Z + 2 = 25 ∨ Z + 2 = 49 ∨ Z + 2 = 289 := by
    have e : Z + 2 = 2 ^ α * 3 ^ β + 1 := by omega
    rw [e] at pp2 ⊢
    exact R_oeis_a088983_R1_H1_R1_H2_R1.pp_plus hα hβ pp2
  rcases (Nat.Prime.dvd_mul hr).mp hd with hd1 | hd2
  · left
    have := (Nat.prime_dvd_prime_iff_eq hr pZ).mp hd1
    omega
  · rcases pZ2 with q | q | q | q
    · right; left
      have := (Nat.prime_dvd_prime_iff_eq hr q).mp hd2
      omega
    · right; right; left
      rw [q] at hd2
      have : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 5 ^ 2 by norm_num; exact hd2))
      exact ⟨by omega, this⟩
    · right; right; right; left
      rw [q] at hd2
      have : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 7 ^ 2 by norm_num; exact hd2))
      exact ⟨by omega, this⟩
    · right; right; right; right
      rw [q] at hd2
      have : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 17 ^ 2 by norm_num; exact hd2))
      exact ⟨by omega, this⟩

/-- Cube, plus side: Y = 2^s*3^t (s, t ≥ 1), 5 ∣ Y^3 + 1 and ω(Y^3 + 1) = 2 is impossible.
Y^3 + 1 = (Y+1)(Y^2-Y+1) with coprime factors; 5 never divides Y^2 - Y + 1, so Y + 1 is a power
of 5, hence Y = 24 by PP+, and then Y^2 - Y + 1 = 553 = 7 * 79 is not a prime power. -/
theorem j_cube_plus {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (h5 : 5 ∣ (2 ^ s * 3 ^ t) ^ 3 + 1)
    (hω : ((2 ^ s * 3 ^ t) ^ 3 + 1).primeFactors.card = 2) : False := by
  have h2 : 2 ∣ 2 ^ s * 3 ^ t := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3 : 3 ∣ 2 ^ s * 3 ^ t := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ s * 3 ^ t := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ s * 3 ^ t = Z + 1 := ⟨2 ^ s * 3 ^ t - 1, by omega⟩
  have hfac : (2 ^ s * 3 ^ t) ^ 3 + 1 = (Z + 2) * (Z * (Z + 1) + 1) := by rw [hZ]; ring
  have hcop : Nat.Coprime (Z + 2) (Z * (Z + 1) + 1) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2'
    have hsq : (Z + 2) ^ 2 = (Z * (Z + 1) + 1) + 3 * (Z + 1) := by ring
    have hp1 : p ∣ (Z * (Z + 1) + 1) + 3 * (Z + 1) := by
      rw [← hsq]; exact dvd_pow h1 (by norm_num)
    have hp3 : p ∣ 3 * (Z + 1) := (Nat.dvd_add_right h2').mp hp1
    rcases (Nat.Prime.dvd_mul hp).mp hp3 with q | q
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp q
      subst this
      omega
    · have : p ∣ 1 := by
        have e : Z + 2 = (Z + 1) + 1 := by ring
        rw [e] at h1
        exact (Nat.dvd_add_right q).mp h1
      exact hp.ne_one (Nat.dvd_one.mp this)
  rw [hfac] at hω h5
  have hZ5 : 5 ≤ Z := by omega
  have hZZ : 0 < Z * (Z + 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨pp1, pp2⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.h4_split (by omega)
    (by omega) hcop hω
  have hF5 : ¬ 5 ∣ Z * (Z + 1) + 1 := by
    intro hd
    have hz := Nat.mod_lt Z (show 5 > 0 by norm_num)
    have key : (Z * (Z + 1) + 1) % 5 = ((Z % 5) * ((Z % 5) + 1) + 1) % 5 := by
      simp [Nat.add_mod, Nat.mul_mod]
    interval_cases hzz : Z % 5 <;> omega
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with q | q
  · have e : Z + 2 = 2 ^ s * 3 ^ t + 1 := by omega
    rw [e] at pp1 q
    rcases R_oeis_a088983_R1_H1_R1_H2_R1.pp_plus hs ht pp1 with r | r | r | r
    · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) r).mp q
      omega
    · have hZ23 : Z = 23 := by omega
      subst hZ23
      obtain ⟨j, hj⟩ := j_pow_of_dvd (by norm_num) pp2 (show 7 ∣ 23 * (23 + 1) + 1 by norm_num)
      have h79 : 79 ∣ 7 ^ j := by rw [← hj]; norm_num
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (by norm_num)).mp
        ((show Nat.Prime 79 by norm_num).dvd_of_dvd_pow h79)
      omega
    · omega
    · omega
  · exact hF5 q

/-- Cube, minus side: Y = 2^s*3^t (s, t ≥ 1), 5 ∣ Y^3 - 1 and ω(Y^3 - 1) = 2 give Y = 6.
Y^3 - 1 = (Y-1)(Y^2+Y+1) with coprime factors; 5 never divides Y^2 + Y + 1, so Y - 1 is a power
of 5 and, by PP-, the prime 5. -/
theorem j_cube_minus {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (h5 : 5 ∣ (2 ^ s * 3 ^ t) ^ 3 - 1)
    (hω : ((2 ^ s * 3 ^ t) ^ 3 - 1).primeFactors.card = 2) : 2 ^ s * 3 ^ t = 6 := by
  have h2 : 2 ∣ 2 ^ s * 3 ^ t := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3 : 3 ∣ 2 ^ s * 3 ^ t := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ s * 3 ^ t := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ s * 3 ^ t = Z + 1 := ⟨2 ^ s * 3 ^ t - 1, by omega⟩
  have hfac : (2 ^ s * 3 ^ t) ^ 3 - 1 = Z * (Z * (Z + 3) + 3) := by
    rw [hZ]
    have e : (Z + 1) ^ 3 = Z * (Z * (Z + 3) + 3) + 1 := by ring
    omega
  have hcop : Nat.Coprime Z (Z * (Z + 3) + 3) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2'
    have hm : p ∣ Z * (Z + 3) := dvd_mul_of_dvd_left h1 _
    have hp3 : p ∣ 3 := (Nat.dvd_add_right hm).mp h2'
    have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst this
    omega
  rw [hfac] at hω h5
  have hZ5 : 5 ≤ Z := by omega
  obtain ⟨pp1, -⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.h4_split (by omega)
    (by omega) hcop hω
  have hG5 : ¬ 5 ∣ Z * (Z + 3) + 3 := by
    intro hd
    have hz := Nat.mod_lt Z (show 5 > 0 by norm_num)
    have key : (Z * (Z + 3) + 3) % 5 = ((Z % 5) * ((Z % 5) + 3) + 3) % 5 := by
      simp [Nat.add_mod, Nat.mul_mod]
    interval_cases hzz : Z % 5 <;> omega
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with q | q
  · have e : Z = 2 ^ s * 3 ^ t - 1 := by omega
    rw [e] at pp1 q
    have pr := R_oeis_a088983_R1_H1_R1_H2_R1.pp_minus hs ht pp1
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) pr).mp q
    omega
  · exact absurd q hG5

/-- Neither 5 nor 7 divides 2^a*3^b. -/
theorem j_not5 (a b : ℕ) : ¬ 5 ∣ 2 ^ a * 3 ^ b := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with q | q
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
      ((show Nat.Prime 5 by norm_num).dvd_of_dvd_pow q)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
      ((show Nat.Prime 5 by norm_num).dvd_of_dvd_pow q)
    omega

theorem j_not7 (a b : ℕ) : ¬ 7 ∣ 2 ^ a * 3 ^ b := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with q | q
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
      ((show Nat.Prime 7 by norm_num).dvd_of_dvd_pow q)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
      ((show Nat.Prime 7 by norm_num).dvd_of_dvd_pow q)
    omega

/-- The centre 36N as 2^(a+2)*3^(b+2). -/
theorem j_centre (a b : ℕ) : 36 * (2 ^ a * 3 ^ b) = 2 ^ (a + 2) * 3 ^ (b + 2) := by ring

/-- The centre as a cube when 3 divides a + 2 and b + 2. -/
theorem j_cube_centre {a b s t : ℕ} (hs : a + 2 = 3 * s) (ht : b + 2 = 3 * t) :
    36 * (2 ^ a * 3 ^ b) = (2 ^ s * 3 ^ t) ^ 3 := by
  rw [j_centre, hs, ht]; ring

/-- The centre as a square when a and b are even. -/
theorem j_sq_centre (c d : ℕ) : 36 * (2 ^ (2 * c) * 3 ^ (2 * d)) = (2 ^ (c + 1) * 3 ^ (d + 1)) ^ 2 := by
  ring

/-- With 12N+1 and 18N+1 prime (N ≥ 33, 5 ∤ N), N is 1 or 4 mod 5. -/
theorem j_mod5 {N : ℕ} (h5 : ¬ 5 ∣ N) (big : 33 ≤ N) (p12 : (12 * N + 1).Prime)
    (p18 : (18 * N + 1).Prime) : N % 5 = 1 ∨ N % 5 = 4 := by
  have h : N % 5 = 1 ∨ N % 5 = 2 ∨ N % 5 = 3 ∨ N % 5 = 4 := by omega
  rcases h with h | h | h | h
  · left; exact h
  · exact (j_no_prime (r := 5) p12 (by norm_num) (by omega) (by omega)).elim
  · exact (j_no_prime (r := 5) p18 (by norm_num) (by omega) (by omega)).elim
  · right; exact h

/-- In the square family (a, b even, both ≥ 1) a prime r in {5, 7} dividing C - 1 contradicts
ω(C - 1) = 2: by `j_sq` it would be Y ± 1 or one of (24, 5), (48, 7), but Y ≥ 36 and 9 ∣ Y. -/
theorem j_sq_kill {a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hea : 2 ∣ a) (heb : 2 ∣ b)
    (hr : r = 5 ∨ r = 7) (hd : r ∣ 36 * (2 ^ a * 3 ^ b) - 1)
    (hm : (36 * (2 ^ a * 3 ^ b) - 1).primeFactors.card = 2) : False := by
  obtain ⟨c, rfl⟩ := hea
  obtain ⟨d, rfl⟩ := heb
  rw [j_sq_centre] at hd hm
  have hc : 1 ≤ c := by omega
  have hd1 : 1 ≤ d := by omega
  have h4 : 4 ≤ 2 ^ (c + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have h9 : 9 ≤ 3 ^ (d + 1) := by
    have : 3 ^ 2 ≤ 3 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have h36 : 36 ≤ 2 ^ (c + 1) * 3 ^ (d + 1) := by
    calc 36 = 4 * 9 := by norm_num
      _ ≤ 2 ^ (c + 1) * 3 ^ (d + 1) := Nat.mul_le_mul h4 h9
  have h9d : 9 ∣ 2 ^ (c + 1) * 3 ^ (d + 1) :=
    dvd_mul_of_dvd_right (by rw [show (9:ℕ) = 3 ^ 2 by norm_num]; exact pow_dvd_pow 3 (by omega)) _
  have hrp : r.Prime := by rcases hr with rfl | rfl <;> norm_num
  rcases j_sq (by omega) (by omega) hrp hd hm with h | h | h | h | h <;> omega

/-- On the axis b = 0 with a even and 7 ∣ C - 1, ω(C - 1) = 2 forces a = 6 (N = 64):
C = (3*2^(a/2+1))^2 and `j_sq` with r = 7 leaves Y + 1 = 49. -/
theorem j_axis_b0_sq {a : ℕ} (ha7 : 7 ≤ a) (hev : a % 2 = 0) (h7 : 7 ∣ 36 * 2 ^ a - 1)
    (hm : (36 * 2 ^ a - 1).primeFactors.card = 2) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
  have hY : 36 * 2 ^ (2 * c) = (2 ^ (c + 1) * 3 ^ 1) ^ 2 := by ring
  rw [hY] at hm h7
  have h32 : 32 ≤ 2 ^ (c + 1) := by
    have : 2 ^ 5 ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  rcases j_sq (by omega) le_rfl (by norm_num) h7 hm with q | q | q | q | q <;>
    rw [pow_one] at q <;> omega

/-- The exponent bounds on the axis b = 0: 33 ≤ 2^a and 2^a ≠ 64 give a ≥ 7. -/
theorem j_axis_b0_big {a : ℕ} (big : 33 ≤ 2 ^ a) (n64 : 2 ^ a ≠ 64) : 7 ≤ a := by
  have ha6 : 6 ≤ a := by
    by_contra h
    have : 2 ^ a ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  by_contra h
  have : a = 6 := by omega
  subst this
  norm_num at n64

/-- H2 on the axis b = 0 (N = 2^a, a ≥ 7): mod 5 gives a = 2 mod 4; mod 7 kills a = 2 mod 3,
mod 13 kills a = 1 mod 3 (then a = 10 mod 12 and 13 ∣ 9N+1), and a = 0 mod 3 gives 7 ∣ C - 1. -/
theorem j_axis_b0_h2 {a : ℕ} (big : 33 ≤ 2 ^ a) (n64 : 2 ^ a ≠ 64) (p9 : (9 * 2 ^ a + 1).Prime)
    (p12 : (12 * 2 ^ a + 1).Prime) (p18 : (18 * 2 ^ a + 1).Prime)
    (hm : (36 * 2 ^ a - 1).primeFactors.card = 2) : False := by
  have ha7 := j_axis_b0_big big n64
  have c5 := j_pmod (a := 2) (M := 5) (d := 4) (by decide) a
  have c7 := j_pmod (a := 2) (M := 7) (d := 3) (by decide) a
  have c13 := j_pmod (a := 2) (M := 13) (d := 12) (by decide) a
  have h42 : a % 4 = 2 := by
    have h4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · rw [h] at c5
      norm_num at c5
      exact (j_no_prime (r := 5) p9 (by norm_num) (by clear hm; omega) (by omega)).elim
    · rw [h] at c5
      norm_num at c5
      exact (j_no_prime (r := 5) p12 (by norm_num) (by clear hm; omega) (by omega)).elim
    · exact h
    · rw [h] at c5
      norm_num at c5
      exact (j_no_prime (r := 5) p18 (by norm_num) (by clear hm; omega) (by omega)).elim
  have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h3 with h | h | h
  · rw [h] at c7
    norm_num at c7
    exact j_axis_b0_sq ha7 (by omega) (by clear hm; omega) hm
  · rw [show a % 12 = 10 by omega] at c13
    norm_num at c13
    exact j_no_prime (r := 13) p9 (by norm_num) (by clear hm; omega) (by omega)
  · rw [h] at c7
    norm_num at c7
    exact j_no_prime (r := 7) p12 (by norm_num) (by clear hm; omega) (by omega)

/-- N = 2^a*3^b is never divisible by 7, and the three primes 9N+1, 12N+1, 18N+1 leave
N = 1, 2 or 6 mod 7. -/
theorem j_mod7_h2 {N : ℕ} (h7 : ¬ 7 ∣ N) (big : 33 ≤ N) (p9 : (9 * N + 1).Prime)
    (p12 : (12 * N + 1).Prime) (p18 : (18 * N + 1).Prime) :
    N % 7 = 1 ∨ N % 7 = 2 ∨ N % 7 = 6 := by
  have h0 : N % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
  have h3 : N % 7 ≠ 3 := fun h => j_no_prime (r := 7) p9 (by norm_num) (by omega) (by omega)
  have h4 : N % 7 ≠ 4 := fun h => j_no_prime (r := 7) p12 (by norm_num) (by omega) (by omega)
  have h5 : N % 7 ≠ 5 := fun h => j_no_prime (r := 7) p18 (by norm_num) (by omega) (by omega)
  omega

/-- Interior of H2 with N = 1 mod 7 (7 divides 36N - 1 and 5 divides 36N + 1): the axis b = 0,
the cube family, the square family of this class and the 5*7 S-unit class are removed. -/
def H1 : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 33 ≤ 2^a*3^b →
    (2^a*3^b) % 5 = 4 → (2^a*3^b) % 7 = 1 →
    ¬ (3 ∣ a + 2 ∧ 3 ∣ b + 2) → ¬ (2 ∣ a ∧ 2 ∣ b) →
    (9*(2^a*3^b)+1).Prime → (12*(2^a*3^b)+1).Prime → (18*(2^a*3^b)+1).Prime →
    (36*(2^a*3^b)-1).primeFactors.card ≠ 2 ∨ (36*(2^a*3^b)+1).primeFactors.card ≠ 2

/-- Interior of H2 with N = 2 mod 7 (7 divides neither 36N - 1 nor 36N + 1; 5 divides 36N + 1),
with the axis b = 0 and the cube family removed. -/
def H2 : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 33 ≤ 2^a*3^b →
    (2^a*3^b) % 5 = 4 → (2^a*3^b) % 7 = 2 →
    ¬ (3 ∣ a + 2 ∧ 3 ∣ b + 2) →
    (9*(2^a*3^b)+1).Prime → (12*(2^a*3^b)+1).Prime → (18*(2^a*3^b)+1).Prime →
    (36*(2^a*3^b)-1).primeFactors.card ≠ 2 ∨ (36*(2^a*3^b)+1).primeFactors.card ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a088983_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b ha big n64 p9 p12 p18
  by_cases hm : (36*(2^a*3^b)-1).primeFactors.card = 2
  swap
  · exact Or.inl hm
  by_cases hp : (36*(2^a*3^b)+1).primeFactors.card = 2
  swap
  · exact Or.inr hp
  exfalso
  rcases Nat.eq_zero_or_pos b with hb0 | hb
  · subst hb0
    simp only [pow_zero, mul_one] at big n64 p9 p12 p18 hm hp
    exact j_axis_b0_h2 big n64 p9 p12 p18 hm
  have h5 : (2^a*3^b) % 5 = 4 := by
    rcases j_mod5 (j_not5 a b) big p12 p18 with h | h
    · exact (j_no_prime (r := 5) p9 (by norm_num) (by omega) (by omega)).elim
    · exact h
  have h7 := j_mod7_h2 (j_not7 a b) big p9 p12 p18
  have e := j_centre a b
  have hnc : ¬ (3 ∣ a + 2 ∧ 3 ∣ b + 2) := by
    rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have hs1 : 1 ≤ s := by omega
    have ht1 : 1 ≤ t := by omega
    have hC := j_cube_centre hs ht
    have d5 : 5 ∣ (2 ^ s * 3 ^ t) ^ 3 + 1 := by rw [← hC]; omega
    rw [hC] at hp
    exact j_cube_plus hs1 ht1 d5 hp
  rcases h7 with h7 | h7 | h7
  · have hns : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨ea, eb⟩ =>
      j_sq_kill ha hb ea eb (Or.inr rfl) (by omega) hm
    rcases h1 a b ha hb big h5 h7 hnc hns p9 p12 p18 with h | h
    · exact h hm
    · exact h hp
  · rcases h2 a b ha hb big h5 h7 hnc p9 p12 p18 with h | h
    · exact h hm
    · exact h hp
  · rw [e] at hp
    exact j_sunit_plus (by omega) (by omega) (by rw [← e]; omega) (by rw [← e]; omega) hp

end OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1

namespace Child0

/-!
# oeis-a088983.R1.H1.R1.H2.R1.H2.R1.H1: the hypotheses are incompatible

Write N = 2^a 3^b. Modulo 7, 2 = 3^2, so N = 3^(2a+b); 3 has order 6, so N = 1 (mod 7) gives
2a + b = 0 (mod 6), and b is even. Modulo 5, 3 = 2^3, so N = 2^(a+3b); 2 has order 4, so
N = 4 = 2^2 (mod 5) gives a + 3b = 2 (mod 4), and with b even, a is even. This contradicts the
hypothesis that a and b are not both even, so the step holds with nothing left to prove.
The residues are checked by `decide` over a mod 4, b mod 4 and a mod 3, b mod 6.
-/

namespace A088983C21

/-- x^a mod M depends only on a mod d when x^d = 1 (mod M). -/
theorem pow_mod_period {x d M : ℕ} (a : ℕ) (hM : 2 ≤ M) (h : x ^ d % M = 1) :
    x ^ a % M = x ^ (a % d) % M := by
  have e : x ^ a = (x ^ d) ^ (a / d) * x ^ (a % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, Nat.mul_mod, Nat.pow_mod, h, one_pow, Nat.one_mod_eq_one.mpr (by omega), one_mul,
    Nat.mod_mod]

/-- N = 4 (mod 5) and N = 1 (mod 7) force a and b to be even. -/
theorem even_even {a b : ℕ} (h5 : (2^a*3^b) % 5 = 4) (h7 : (2^a*3^b) % 7 = 1) :
    2 ∣ a ∧ 2 ∣ b := by
  have e5 : (2^a*3^b) % 5 = (2^(a%4) * 3^(b%4)) % 5 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^4 % 5 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^4 % 5 = 1), ← Nat.mul_mod]
  have e7 : (2^a*3^b) % 7 = (2^(a%3) * 3^(b%6)) % 7 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^3 % 7 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^6 % 7 = 1), ← Nat.mul_mod]
  rw [e5] at h5
  rw [e7] at h7
  have key5 : ∀ r : ℕ, r < 4 → ∀ s : ℕ, s < 4 → (2^r * 3^s) % 5 = 4 →
      (r + 3 * s) % 4 = 2 := by decide
  have key7 : ∀ r : ℕ, r < 3 → ∀ s : ℕ, s < 6 → (2^r * 3^s) % 7 = 1 → s % 2 = 0 := by decide
  have k5 := key5 (a % 4) (Nat.mod_lt _ (by norm_num)) (b % 4) (Nat.mod_lt _ (by norm_num)) h5
  have k7 := key7 (a % 3) (Nat.mod_lt _ (by norm_num)) (b % 6) (Nat.mod_lt _ (by norm_num)) h7
  constructor <;> omega

end A088983C21

theorem result : OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b _ _ _ h5 h7 _ hsq _ _ _
  exact absurd (A088983C21.even_even h5 h7) hsq

end Child0

namespace Child1

/-!
# oeis-a088983.R1.H1.R1.H2.R1.H2.R1.H2: the step holds

Write N = 2^a 3^b with a, b ≥ 1, N ≥ 33, N = 4 (mod 5), N = 2 (mod 7), and 9N+1, 18N+1 prime.
We show that 36N - 1 or 36N + 1 does not have exactly two distinct prime factors.

1. Parity. Modulo 5, 3 = 2^3, so N = 2^(a+3b) and N = 4 = 2^2 gives a + 3b = 2 (mod 4). Modulo 7,
   2 = 3^2, so N = 3^(2a+b) and N = 2 = 3^2 gives 2a + b = 2 (mod 6), so b is even. Hence
   (a mod 4, b mod 4) is (0, 2) or (2, 0).
2. Class (0, 2): with a = 4m and b + 2 = 4n, 36N + 1 = 4X^4 + 1 = (2X(X+1)+1)(2X(X-1)+1) with
   X = 2^m 3^n (Sophie Germain), and 5 divides one factor. Lifting the exponent at 2 and at 3
   shows that this factor is not a power of 5, so 36N + 1 has at least three prime factors
   (`sg_plus`, Theorem SG, proved with Mathlib only).
3. Class (2, 0): by N = 2 (mod 7), (a mod 3, b mod 6) is (0, 2), (1, 0) or (2, 4).
   - (0, 2): a = 6 and b = 8 (mod 12), so N = 2^6 3^2 = 4 (mod 13) and 13 divides 36N - 1.
     With a = 2c, b = 2d, 36N - 1 = Y^2 - 1 for Y = 2^(c+1) 3^(d+1) ≥ 36, and `j_sq` of the
     parent says that a prime divisor of Y^2 - 1 is Y - 1 or Y + 1 (or one of three small
     exceptions) once ω(Y^2 - 1) = 2. Neither 12 nor 14 is at least 36.
   - (1, 0): a = 10 and b = 0 (mod 12), so N = 2^10 = 10 (mod 13) and 13 divides 9N + 1 > 13.
   - (2, 4): a = 3u + 2 and b = 3v + 1, so 18N = x^3 with x = 2^(u+1) 3^(v+1) ≥ 6 and
     18N + 1 = (x + 1)(x^2 - x + 1) is not prime.

The first part of the namespace `A088983C22` is Theorem SG with its lemmas; the rest is the class
(2, 0) and the assembly. Only Mathlib and the parent module are used.
-/

namespace A088983C22

/-- Sophie Germain: 4s^4 + 1 = (2s(s+1)+1)(2s(s-1)+1). -/
theorem sophie (s : ℕ) (hs : 1 ≤ s) :
    4 * s ^ 4 + 1 = (2 * (s * (s + 1)) + 1) * (2 * (s * (s - 1)) + 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-- The two Sophie Germain factors are coprime: a common prime divides their difference 4s,
so it is 2 (but the factors are odd) or divides s (but the factors are 1 mod s). -/
theorem coprime_factors (s : ℕ) (hs : 1 ≤ s) :
    Nat.Coprime (2 * (s * (s + 1)) + 1) (2 * (s * (s - 1)) + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hdiff : 2 * (s * (s + 1)) + 1 = (2 * (s * (s - 1)) + 1) + 4 * s := by
    obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h1' : p ∣ (2 * (s * (s - 1)) + 1) + 4 * s := by
    rw [← hdiff]
    exact h1
  have h4s : p ∣ 4 * s := (Nat.dvd_add_right h2).mp h1'
  rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | hsd
  · have h2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
    subst hp2
    omega
  · have hm : p ∣ 2 * (s * (s + 1)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hsd (s + 1)) 2
    have h1'' : p ∣ 1 := (Nat.dvd_add_right hm).mp h1
    exact hp.ne_one (Nat.dvd_one.mp h1'')

/-- ω(u*v) = 2 with u, v ≥ 2 coprime: both u and v are prime powers. -/
theorem split {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hc : Nat.Coprime u v)
    (h : (u * v).primeFactors.card = 2) : IsPrimePow u ∧ IsPrimePow v := by
  rw [Nat.primeFactors_mul (by omega) (by omega),
    Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h
  have hu1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < u)).card_pos
  have hv1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < v)).card_pos
  exact ⟨isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega),
    isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)⟩

/-- A prime power divisible by 5 is a power of 5. -/
theorem pow_five {M : ℕ} (hpp : IsPrimePow M) (h5 : 5 ∣ M) : ∃ j, M = 5 ^ j := by
  obtain ⟨p, j, hp, -, rfl⟩ := (isPrimePow_nat_iff M).mp hpp
  have e : 5 = p :=
    (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5)
  exact ⟨j, by rw [e]⟩

/-- Lifting the exponent at 3: v_3(25^c - 1) = v_3(24) + v_3(c) = 1 + v_3(c), so if 3^m divides
25^c - 1 (c ≠ 0), then 3^(m-1) divides c. -/
theorem lte3 {m c : ℕ} (hc : c ≠ 0) (h : 3 ^ m ∣ 25 ^ c - 1) : 3 ^ (m - 1) ∣ c := by
  have hne : 25 ^ c - 1 ≠ 0 := by
    have : 1 < 25 ^ c := Nat.one_lt_pow hc (by norm_num)
    omega
  have hmul : padicValNat 3 (3 * 8) = padicValNat 3 3 + padicValNat 3 8 :=
    padicValNat.mul (by norm_num) (by norm_num)
  have h33 : padicValNat 3 3 = 1 := padicValNat_self
  have h38 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have h24 : padicValNat 3 (25 - 1) = 1 := by
    rw [show (25:ℕ) - 1 = 3 * 8 by norm_num, hmul, h33, h38]
  have hv : padicValNat 3 (25 ^ c - 1) = 1 + padicValNat 3 c := by
    have := padicValNat.pow_sub_pow (p := 3) (x := 25) (y := 1) ⟨1, by norm_num⟩ (by norm_num)
      (by norm_num) (by norm_num) hc
    rw [one_pow] at this
    rw [this, h24]
  have hm : m ≤ padicValNat 3 (25 ^ c - 1) := (padicValNat_dvd_iff_le hne).mp h
  exact (padicValNat_dvd_iff_le hc).mpr (by omega)

/-- Lifting the exponent at 2: for even j ≠ 0, v_2(5^j - 1) + 1 = v_2(6) + v_2(4) + v_2(j),
that is v_2(5^j - 1) = 2 + v_2(j). So if 2^m divides 5^j - 1, then 2^(m-2) divides j. -/
theorem lte2 {m j : ℕ} (hj : j ≠ 0) (he : Even j) (h : 2 ^ m ∣ 5 ^ j - 1) : 2 ^ (m - 2) ∣ j := by
  have hne : 5 ^ j - 1 ≠ 0 := by
    have : 1 < 5 ^ j := Nat.one_lt_pow hj (by norm_num)
    omega
  have hv := padicValNat.pow_two_sub_one (x := 5) (n := j) (by norm_num) (by norm_num) hj he
  have h6 : padicValNat 2 (5 + 1) = 1 := by
    rw [show (5:ℕ) + 1 = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  have h4 : padicValNat 2 (5 - 1) = 2 := by
    rw [show (5:ℕ) - 1 = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  have hm : m ≤ padicValNat 2 (5 ^ j - 1) := (padicValNat_dvd_iff_le hne).mp h
  exact (padicValNat_dvd_iff_le hj).mpr (by omega)

/-- 432 K^2 < 25^K for K ≥ 3 (3888 < 15625 at K = 3; the left side grows at most 16/9 times,
the right side 25 times). -/
theorem big_pow {K : ℕ} (hK : 3 ≤ K) : 432 * K ^ 2 < 25 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    have h1 : (K + 1) ^ 2 ≤ 25 * K ^ 2 := by nlinarith
    calc 432 * (K + 1) ^ 2 ≤ 432 * (25 * K ^ 2) := Nat.mul_le_mul_left 432 h1
      _ = 25 * (432 * K ^ 2) := by ring
      _ < 25 * 25 ^ K := by omega
      _ = 25 ^ (K + 1) := by ring

/-- The powers of 5 below 3125. -/
theorem five_pow_cases {j : ℕ} (h : 5 ^ j < 3125) :
    5 ^ j = 1 ∨ 5 ^ j = 5 ∨ 5 ^ j = 25 ∨ 5 ^ j = 125 ∨ 5 ^ j = 625 := by
  have hj : j < 5 := by
    by_contra hge
    have : 5 ^ 5 ≤ 5 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  interval_cases j <;> simp

/-- 5^j odd: if j is odd then 5^j = 2 (mod 3). -/
theorem five_pow_mod3 (k : ℕ) : 5 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- The key step. A Sophie Germain factor 2(Xt)+1 with X = 2^m 3^n (m, n ≥ 1) and t = X ± 1
is never a power of 5. -/
theorem factor_absurd {m n X t j : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hX : X = 2 ^ m * 3 ^ n)
    (ht : t = X + 1 ∨ t + 1 = X) (hF : 5 ^ j = 2 * (X * t) + 1) : False := by
  have h2m : 2 ≤ 2 ^ m := by
    calc (2:ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h3n : 3 ≤ 3 ^ n := by
    calc (3:ℕ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hX6 : 6 ≤ X := by
    rw [hX]
    calc (6:ℕ) = 2 * 3 := by norm_num
      _ ≤ 2 ^ m * 3 ^ n := Nat.mul_le_mul h2m h3n
  have htX : t ≤ X + 1 := by omega
  have ht1 : 1 ≤ t := by omega
  -- j ≠ 0
  have hj : j ≠ 0 := by
    rintro rfl
    have : 0 < X * t := Nat.mul_pos (by omega) (by omega)
    rw [pow_zero] at hF
    omega
  -- 5^j = 1 (mod 2X)
  have hmod : 5 ^ j % (2 * X) = 1 := by
    rw [hF, show 2 * (X * t) + 1 = 1 + 2 * X * t by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hdvd : 2 * X ∣ 5 ^ j - 1 := by
    have hdm := Nat.div_add_mod (5 ^ j) (2 * X)
    rw [hmod] at hdm
    exact ⟨5 ^ j / (2 * X), by omega⟩
  have h2 : 2 ^ (m + 1) ∣ 5 ^ j - 1 :=
    dvd_trans ⟨3 ^ n, by rw [hX]; ring⟩ hdvd
  have h3 : 3 ^ n ∣ 5 ^ j - 1 :=
    dvd_trans ⟨2 ^ (m + 1), by rw [hX]; ring⟩ hdvd
  -- j is even, since 3 divides 5^j - 1
  have hjeven : j % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · exact e
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
      have h5 := five_pow_mod3 k
      have h3' : 3 ∣ 5 ^ (2 * k + 1) - 1 := dvd_trans (dvd_pow_self 3 (by omega)) h3
      omega
  obtain ⟨c, rfl⟩ : ∃ c, j = 2 * c := ⟨j / 2, by omega⟩
  have hc : c ≠ 0 := by omega
  have e25 : (5:ℕ) ^ (2 * c) = 25 ^ c := by
    rw [pow_mul]
    norm_num
  -- 3-adic: 3^(n-1) ∣ c
  have hc3 : 3 ^ (n - 1) ∣ c := by
    rw [e25] at h3
    exact lte3 hc h3
  -- 2-adic: 2^(m-2) ∣ c
  have hc2 : 2 ^ (m - 2) ∣ c := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · rw [show m - 2 = 0 by omega, pow_zero]
      exact one_dvd c
    · have h' : 2 ^ (m + 1 - 2) ∣ 2 * c := lte2 (by omega) (even_two_mul c) h2
      rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ, mul_comm] at h'
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h'
  -- K = 2^(m-2) 3^(n-1) ≤ c
  have hcop : Nat.Coprime (2 ^ (m - 2)) (3 ^ (n - 1)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have hK : 2 ^ (m - 2) * 3 ^ (n - 1) ∣ c := hcop.mul_dvd_of_dvd_of_dvd hc2 hc3
  have hKc : 2 ^ (m - 2) * 3 ^ (n - 1) ≤ c := Nat.le_of_dvd (by omega) hK
  -- X ≤ 12 K
  have h2le : 2 ^ m ≤ 4 * 2 ^ (m - 2) := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · interval_cases m
      simp
    · have e : 2 ^ m = 2 ^ (m - 2) * 2 ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [e]
      omega
  have h3eq : 3 ^ n = 3 * 3 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hX12 : X ≤ 12 * (2 ^ (m - 2) * 3 ^ (n - 1)) := by
    rw [hX]
    calc 2 ^ m * 3 ^ n ≤ (4 * 2 ^ (m - 2)) * (3 * 3 ^ (n - 1)) :=
          Nat.mul_le_mul h2le (le_of_eq h3eq)
      _ = 12 * (2 ^ (m - 2) * 3 ^ (n - 1)) := by ring
  -- size: 5^j = 2Xt + 1 ≤ 3X^2 ≤ 432 K^2
  obtain ⟨K, hKdef⟩ : ∃ K, K = 2 ^ (m - 2) * 3 ^ (n - 1) := ⟨_, rfl⟩
  rw [← hKdef] at hKc hX12
  have hsize : 25 ^ c ≤ 432 * K ^ 2 := by
    rw [← e25, hF]
    have h1 : X * t ≤ X * (X + 1) := Nat.mul_le_mul_left X htX
    have h4 : 6 * X ≤ X * X := Nat.mul_le_mul_right X hX6
    have h5 : X * X ≤ (12 * K) * (12 * K) := Nat.mul_le_mul hX12 hX12
    nlinarith
  have hpowc : 25 ^ K ≤ 25 ^ c := Nat.pow_le_pow_right (by norm_num) hKc
  -- so K ≤ 2
  have hK2 : K ≤ 2 := by
    by_contra hgt
    have := big_pow (K := K) (by omega)
    omega
  -- hence n = 1 and m ≤ 3
  have h2pos : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
  have h3pos : 1 ≤ 3 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hn1 : n = 1 := by
    by_contra hne
    have h33 : 3 ≤ 3 ^ (n - 1) := by
      calc (3:ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 3 ^ (n - 1) ≤ K := by
      rw [hKdef]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hm3 : m ≤ 3 := by
    by_contra hgt
    have h44 : 4 ≤ 2 ^ (m - 2) := by
      calc (4:ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (m - 2) ≤ K := by
      rw [hKdef]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- the cases X = 6, 12, 24
  subst hn1
  rw [← e25] at hpowc hsize
  interval_cases m
  · norm_num at hX
    subst hX
    have hb : 5 ^ (2 * c) < 3125 := by omega
    rcases five_pow_cases hb with h | h | h | h | h <;> omega
  · norm_num at hX
    subst hX
    have hb : 5 ^ (2 * c) < 3125 := by omega
    rcases five_pow_cases hb with h | h | h | h | h <;> omega
  · norm_num at hX
    subst hX
    have hb : 5 ^ (2 * c) < 3125 := by omega
    rcases five_pow_cases hb with h | h | h | h | h <;> omega

/-- 5 divides 4X^4 + 1 when 5 does not divide X. -/
theorem five_dvd {X : ℕ} (h : ¬ 5 ∣ X) : 5 ∣ 4 * X ^ 4 + 1 := by
  have key : ∀ r : ℕ, r < 5 → r ≠ 0 → (4 * (r ^ 4 % 5) + 1) % 5 = 0 := by decide
  have hr0 : X % 5 ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have e : (4 * X ^ 4 + 1) % 5 = (4 * ((X % 5) ^ 4 % 5) + 1) % 5 := by
    rw [← Nat.pow_mod]
    omega
  apply Nat.dvd_of_mod_eq_zero
  rw [e]
  exact key _ (Nat.mod_lt _ (by norm_num)) hr0

/-- Theorem SG. a = 0 (mod 4), a ≥ 4, b = 2 (mod 4): 36·2^a·3^b + 1 does not have exactly two
distinct prime factors. -/
theorem sg_plus {a b : ℕ} (ha : a % 4 = 0) (ha4 : 4 ≤ a) (hb : b % 4 = 2) :
    (36 * (2 ^ a * 3 ^ b) + 1).primeFactors.card ≠ 2 := by
  intro hC
  obtain ⟨m, rfl⟩ : ∃ m, a = 4 * m := ⟨a / 4, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, b + 2 = 4 * n := ⟨(b + 2) / 4, by omega⟩
  have hm : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ m * 3 ^ n := ⟨_, rfl⟩
  have hX6 : 6 ≤ X := by
    rw [hX]
    calc (6:ℕ) = 2 ^ 1 * 3 ^ 1 := by norm_num
      _ ≤ 2 ^ m * 3 ^ n :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hm)
          (Nat.pow_le_pow_right (by norm_num) hn1)
  have hC4 : 36 * (2 ^ (4 * m) * 3 ^ b) + 1 = 4 * X ^ 4 + 1 := by
    have e3 : (3:ℕ) ^ (4 * n) = 9 * 3 ^ b := by
      rw [← hn, pow_add]
      ring
    rw [hX, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 4, mul_comm n 4, e3]
    ring
  have h5X : ¬ 5 ∣ X := by
    rw [hX]
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h' | h'
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h'
      omega
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h'
      omega
  have h5 := five_dvd h5X
  rw [hC4, sophie X (by omega)] at hC
  rw [sophie X (by omega)] at h5
  have hpos1 : 2 ≤ 2 * (X * (X + 1)) + 1 := by
    have : 0 < X * (X + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hpos2 : 2 ≤ 2 * (X * (X - 1)) + 1 := by
    have : 0 < X * (X - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨hp1, hp2⟩ := split hpos1 hpos2 (coprime_factors X (by omega)) hC
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with hF | hF
  · obtain ⟨j, hj⟩ := pow_five hp1 hF
    exact factor_absurd hm hn1 hX (Or.inl rfl) hj.symm
  · obtain ⟨j, hj⟩ := pow_five hp2 hF
    exact factor_absurd hm hn1 hX (Or.inr (by omega)) hj.symm


/-- x^a mod M depends only on a mod d when x^d = 1 (mod M). -/
theorem pow_mod_period {x d M : ℕ} (a : ℕ) (hM : 2 ≤ M) (h : x ^ d % M = 1) :
    x ^ a % M = x ^ (a % d) % M := by
  have e : x ^ a = (x ^ d) ^ (a / d) * x ^ (a % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, Nat.mul_mod, Nat.pow_mod, h, one_pow, Nat.one_mod_eq_one.mpr (by omega), one_mul,
    Nat.mod_mod]

/-- N = 4 (mod 5) and N = 2 (mod 7) force (a, b) = (0, 2) or (2, 0) (mod 4). -/
theorem square_classes {a b : ℕ} (h5 : (2^a*3^b) % 5 = 4) (h7 : (2^a*3^b) % 7 = 2) :
    (a % 4 = 0 ∧ b % 4 = 2) ∨ (a % 4 = 2 ∧ b % 4 = 0) := by
  have e5 : (2^a*3^b) % 5 = (2^(a%4) * 3^(b%4)) % 5 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^4 % 5 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^4 % 5 = 1), ← Nat.mul_mod]
  have e7 : (2^a*3^b) % 7 = (2^(a%3) * 3^(b%6)) % 7 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^3 % 7 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^6 % 7 = 1), ← Nat.mul_mod]
  rw [e5] at h5
  rw [e7] at h7
  have key5 : ∀ r : ℕ, r < 4 → ∀ s : ℕ, s < 4 → (2^r * 3^s) % 5 = 4 →
      (r + 3 * s) % 4 = 2 := by decide
  have key7 : ∀ r : ℕ, r < 3 → ∀ s : ℕ, s < 6 → (2^r * 3^s) % 7 = 2 → s % 2 = 0 := by decide
  have k5 := key5 (a % 4) (Nat.mod_lt _ (by norm_num)) (b % 4) (Nat.mod_lt _ (by norm_num)) h5
  have k7 := key7 (a % 3) (Nat.mod_lt _ (by norm_num)) (b % 6) (Nat.mod_lt _ (by norm_num)) h7
  omega

/-- 13 divides neither Y - 1 nor Y + 1 for a prime Y ± 1 ≥ 35, so 13 ∣ 36N - 1 contradicts
ω(36N - 1) = 2 when a and b are even (`j_sq` of the parent). -/
theorem kill13 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hea : 2 ∣ a) (heb : 2 ∣ b)
    (hd : 13 ∣ 36 * (2 ^ a * 3 ^ b) - 1)
    (hm : (36 * (2 ^ a * 3 ^ b) - 1).primeFactors.card = 2) : False := by
  obtain ⟨c, rfl⟩ := hea
  obtain ⟨d, rfl⟩ := heb
  rw [OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.j_sq_centre] at hd hm
  have hc : 1 ≤ c := by omega
  have hd1 : 1 ≤ d := by omega
  have h4 : 4 ≤ 2 ^ (c + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have h9 : 9 ≤ 3 ^ (d + 1) := by
    have : 3 ^ 2 ≤ 3 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have h36 : 36 ≤ 2 ^ (c + 1) * 3 ^ (d + 1) := by
    calc 36 = 4 * 9 := by norm_num
      _ ≤ 2 ^ (c + 1) * 3 ^ (d + 1) := Nat.mul_le_mul h4 h9
  rcases OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.j_sq (r := 13) (by omega) (by omega)
    (by norm_num) hd hm with h | h | h | h | h <;> omega

/-- 18 · 2^(3u+2) · 3^(3v+1) is the cube of 2^(u+1) · 3^(v+1). -/
theorem cube18 (u v : ℕ) :
    18 * (2 ^ (3 * u + 2) * 3 ^ (3 * v + 1)) = (2 ^ (u + 1) * 3 ^ (v + 1)) ^ 3 := by
  ring

/-- x^3 + 1 = (x + 1)(x^2 - x + 1) is not prime for x ≥ 2. -/
theorem not_prime_cube_succ {x : ℕ} (hx : 2 ≤ x) : ¬ (x ^ 3 + 1).Prime := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have e : (y + 1) ^ 3 + 1 = (y + 2) * (y ^ 2 + y + 1) := by ring
  rw [e]
  intro hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨_, h⟩
  · have h1 : 1 ≤ y := by omega
    have h2 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ h1
    omega
  · omega

/-- The class a = 2, b = 0 (mod 4) of the step: ω(36N - 1) ≠ 2. -/
theorem class20 {a b : ℕ} (ha4 : a % 4 = 2) (hb4 : b % 4 = 0) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (big : 33 ≤ 2^a*3^b) (h7 : (2^a*3^b) % 7 = 2)
    (p9 : (9*(2^a*3^b)+1).Prime) (p18 : (18*(2^a*3^b)+1).Prime) :
    (36*(2^a*3^b)-1).primeFactors.card ≠ 2 := by
  intro hm
  have e7 : (2^a*3^b) % 7 = (2^(a%3) * 3^(b%6)) % 7 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^3 % 7 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^6 % 7 = 1), ← Nat.mul_mod]
  have e13 : (2^a*3^b) % 13 = (2^(a%12) * 3^(b%3)) % 13 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^12 % 13 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^3 % 13 = 1), ← Nat.mul_mod]
  rw [e7] at h7
  -- (r, s) = (0, 2), (1, 0), (2, 4), encoded as 6r + s = 2, 6, 16
  have key7 : ∀ r : ℕ, r < 3 → ∀ s : ℕ, s < 6 → (2^r * 3^s) % 7 = 2 →
      6 * r + s = 2 ∨ 6 * r + s = 6 ∨ 6 * r + s = 16 := by decide
  have k7 := key7 (a % 3) (Nat.mod_lt _ (by norm_num)) (b % 6) (Nat.mod_lt _ (by norm_num)) h7
  have hr3 : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hs6 : b % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have cases7 : (a % 3 = 0 ∧ b % 6 = 2) ∨ (a % 3 = 1 ∧ b % 6 = 0) ∨ (a % 3 = 2 ∧ b % 6 = 4) := by
    omega
  rcases cases7 with ⟨h3, h6⟩ | ⟨h3, h6⟩ | ⟨h3, h6⟩
  · -- a = 6, b = 8 (mod 12): N = 4 (mod 13), so 13 ∣ 36N - 1
    have ha12 : a % 12 = 6 := by omega
    have hb3 : b % 3 = 2 := by omega
    have n13 : (2^a*3^b) % 13 = 4 := by
      rw [e13, ha12, hb3]
      norm_num
    exact kill13 ha hb (by omega) (by omega) (by omega) hm
  · -- a = 10, b = 0 (mod 12): N = 10 (mod 13), so 13 ∣ 9N + 1
    have ha12 : a % 12 = 10 := by omega
    have hb3 : b % 3 = 0 := by omega
    have n13 : (2^a*3^b) % 13 = 10 := by
      rw [e13, ha12, hb3]
      norm_num
    exact OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.j_no_prime (r := 13) p9 (by norm_num)
      (by omega) (by omega)
  · -- a = 2 (mod 3), b = 1 (mod 3): 18N is a cube
    obtain ⟨u, rfl⟩ : ∃ u, a = 3 * u + 2 := ⟨a / 3, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, b = 3 * v + 1 := ⟨b / 3, by omega⟩
    rw [cube18] at p18
    have h2 : 2 ≤ 2 ^ (u + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (u + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have h3 : 1 ≤ 3 ^ (v + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hx : 2 ≤ 2 ^ (u + 1) * 3 ^ (v + 1) := by
      calc 2 = 2 * 1 := by norm_num
        _ ≤ 2 ^ (u + 1) * 3 ^ (v + 1) := Nat.mul_le_mul h2 h3
    exact not_prime_cube_succ hx p18

end A088983C22

theorem result : OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro a b ha hb big h5 h7 _ p9 _ p18
  rcases A088983C22.square_classes h5 h7 with hs | hs
  · exact Or.inr (A088983C22.sg_plus hs.1 (by omega) hs.2)
  · exact Or.inl (A088983C22.class20 hs.1 hs.2 ha hb big h7 p9 p18)

end Child1

theorem OMA.solution : OMA.R_oeis_a088983_R1_H1_R1_H2_R1.H2 :=
  OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.main Child0.result Child1.result
