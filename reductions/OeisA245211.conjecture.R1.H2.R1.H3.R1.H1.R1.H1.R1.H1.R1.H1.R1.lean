import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1 (`n = m p q`, `m = r^a s^b` with two primes,
`gcd(m, F m) = 1`, some prime of `m` at most `4K`, `K = 4 (a+1)(b+1) + 1` not prime). Removes the unconditional
infinite family **one exponent equal to `1`**, for every `K`. Say `a = 1`; exponents are `≡ 0, 1 (mod 4)`, so
`b ≥ 4` and `K = 8 b + 9`. From `gcd(m, F m) = 1`: `F(r) = P w₁`, `F(s^b) = Q w₂`, `{P, Q} = {p, q}`, `w₁ w₂ ∣ K`
and `X Y = K r s^b` with `X = 2 F(r) + w₁`, `Y = 2 F(s^b) + w₂`. Since `F(t^e) ≡ 1 (mod t)`, `r ∣ X` forces
`r ∣ w₁ + 2`, so (primes above `(K-1)/2`) `w₁ = K`, `r = K + 2`, and then `X = 5 r` gives `s ∣ Y ≡ 3 (mod s)`.
Likewise `s ∣ Y` forces `w₂ = K`, `s = K + 2`, `w₁ = 1`, and `X = 2P + 1` divides `s^b`, so is a power `s^j` with
`j ≥ 2`, never `2·prime + 1`. Otherwise `X = x s^b`, `Y = y r`, `x y = K`, so
`D = s^b - 8 F(s^(b-1)) = 4 w₂ + y (2 + w₁) ∈ [0, K² + 6K]`, while `(s-1)² D = s^b ((s-1)(s-8b-1) + 8) - 8` is
negative for `s ≤ 8b` and at least `8 s^b - 8 > (s-1)² (K² + 6K)` for `s > 8b`.
The rest (every exponent at least `2`, so at least `4`) is split by all primes of `m` at most `4K` (H1) and some
prime above `4K` (H2).
-/

open Finset

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1

/-- `2 Q + 1 = t ^ j` with `t ≥ 5` odd and `j ≥ 2` leaves `Q` composite: `Q = ((t-1)/2) · (t^j - 1)/(t - 1)`. -/
theorem not_prime_of_pow (t j Q : ℕ) (ht : 5 ≤ t) (hto : Odd t) (hj : 2 ≤ j) (hQ : 2 * Q + 1 = t ^ j) :
    ¬ Q.Prime := by
  intro hQp
  obtain ⟨h, rfl⟩ := hto
  have hdvd : (2 * h + 1) - 1 ∣ (2 * h + 1) ^ j - 1 ^ j := Nat.sub_dvd_pow_sub_pow _ _ _
  rw [one_pow, Nat.add_sub_cancel] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hpow : (2 * h + 1) ^ 2 ≤ (2 * h + 1) ^ j := Nat.pow_le_pow_right (by omega) hj
  have hsq : (2 * h + 1) ^ 2 = 4 * (h * h) + 4 * h + 1 := by ring
  generalize hT : (2 * h + 1) ^ j = T at hQ hc hpow
  generalize hW : 2 * h * c = W at hc
  have e1 : 2 * Q = 2 * (h * c) := by
    have : W = 2 * (h * c) := by rw [← hW]; ring
    omega
  have hQc : Q = h * c := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) e1
  have hc2 : 2 ≤ c := by
    by_contra hlt
    push Not at hlt
    have h1 : h * c ≤ h := by
      calc h * c ≤ h * 1 := Nat.mul_le_mul_left h (by omega)
        _ = h := by ring
    have h2 : W ≤ 2 * h := by
      have : W = 2 * (h * c) := by rw [← hW]; ring
      omega
    have h3 : h ≤ h * h := Nat.le_mul_self h
    omega
  rw [hQc] at hQp
  rcases Nat.prime_mul_iff.mp hQp with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

/-- `r ∣ 2 A + w` with `A ≡ 1 (mod r)` forces `r ∣ w + 2`. -/
theorem dvd_two_add (r A w M : ℕ) (hA : A = r * M + 1) (h : r ∣ 2 * A + w) : r ∣ w + 2 := by
  have e : 2 * A + w = r * (2 * M) + (w + 2) := by rw [hA]; ring
  rw [e] at h
  exact (Nat.dvd_add_right ⟨2 * M, rfl⟩).mp h

/-- Case A sizes: `(s-1)² D = v ((s-1)(s-8b-1) + 8) - 8` with `0 ≤ D ≤ K² + 6K`, `K = 8b + 9`, `v ≥ s⁴` and
`s ≥ 4b + 5` is impossible (`s ≤ 8b` makes the right side negative; `s ≥ 8b + 1` makes it at least `8 v - 8`). -/
theorem sizeA (s b v D K : ℤ) (hK : K = 8 * b + 9) (hb : 4 ≤ b) (hs : 4 * b + 5 ≤ s) (hv4 : s ^ 4 ≤ v)
    (hD0 : 0 ≤ D) (hD : D ≤ K * K + 6 * K)
    (heq : (s - 1) ^ 2 * D = v * ((s - 1) * (s - 8 * b - 1) + 8) - 8) : False := by
  have hs0 : 0 < s := by linarith
  have hs4 : 0 < s ^ 4 := pow_pos hs0 4
  have hv0 : 0 < v := lt_of_lt_of_le hs4 hv4
  have hLD : 0 ≤ (s - 1) ^ 2 * D := mul_nonneg (sq_nonneg _) hD0
  rcases le_or_gt s (8 * b) with h | h
  · have hg : (s - 1) * (s - 8 * b - 1) + 8 < 0 := by nlinarith
    have : v * ((s - 1) * (s - 8 * b - 1) + 8) < 0 := mul_neg_of_pos_of_neg hv0 hg
    linarith
  · have hg0 : 0 ≤ (s - 1) * (s - 8 * b - 1) := mul_nonneg (by linarith) (by linarith)
    have h1 : 8 * v ≤ v * ((s - 1) * (s - 8 * b - 1) + 8) := by nlinarith
    have hX : 0 < K * K + 6 * K := by nlinarith
    have h2 : (s - 1) ^ 2 * D ≤ (s - 1) ^ 2 * (K * K + 6 * K) := mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    have h3 : (s - 1) ^ 2 * (K * K + 6 * K) ≤ s ^ 2 * (K * K + 6 * K) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hX.le
    have hKs : K ≤ s + 8 := by linarith
    have h4 : K * K + 6 * K < 8 * s ^ 2 - 1 := by nlinarith
    have h5 : s ^ 2 * (K * K + 6 * K) < s ^ 2 * (8 * s ^ 2 - 1) := mul_lt_mul_of_pos_left h4 (by positivity)
    have h6 : s ^ 2 * (8 * s ^ 2 - 1) ≤ 8 * s ^ 4 - 8 := by nlinarith
    nlinarith

/-- An odd divisor `w` of an odd `K ≥ 11` with `2 w + 3 ≥ K` is `K`. -/
theorem big_divisor (w K : ℕ) (hKo : K % 2 = 1) (hK : 11 ≤ K) (hw : w ∣ K) (hbig : K ≤ 2 * w + 3) : w = K := by
  obtain ⟨c, hc⟩ := hw
  rcases Nat.lt_or_ge c 3 with h3 | h3
  · interval_cases c <;> omega
  · have : w * 3 ≤ w * c := Nat.mul_le_mul_left w h3
    omega

/-- `r ∣ 2 + w` with `w ∣ K`, `K` odd, `K < 2 r`, `K ≥ 11` forces `w = K` and `r = K + 2`. -/
theorem forced (r w K : ℕ) (hKo : K % 2 = 1) (hK : 11 ≤ K) (hw : w ∣ K) (hrK : K < 2 * r) (hwK : w ≤ K)
    (h : r ∣ 2 + w) : w = K ∧ r = K + 2 := by
  obtain ⟨t, ht⟩ := h
  rcases Nat.lt_or_ge t 3 with h3 | h3
  · interval_cases t
    · omega
    · have := big_divisor w K hKo hK hw (by omega)
      omega
    · -- `2 + w = 2 r`, so `w` is even, but `w ∣ K` odd
      obtain ⟨c, hc⟩ := hw
      have hwe : w % 2 = 0 := by omega
      have : K % 2 = 0 := by rw [hc, Nat.mul_mod, hwe]; simp
      omega
  · have : r * 3 ≤ r * t := Nat.mul_le_mul_left r h3
    omega

/-- Exponent `1` at `r` (`m = r s^b`, `b ≥ 4`, `K = 8 b + 9`), any `w₁ w₂ ∣ K`, primes above `(K-1)/2`:
`(2 (1 + 2r) + w₁)(2 B + w₂) = K r s^b` has no solution. -/
theorem one_case_small (r s b B P Q w1 w2 K : ℕ) (hK : K = 8 * b + 9) (hr : r.Prime) (hs : s.Prime) (hb : 4 ≤ b)
    (hw : w1 * w2 ∣ K) (hrK : K < 2 * r) (hsK : K < 2 * s)
    (hBm : ∃ M, B = s * M + 1)
    (hB : ((s : ℤ) - 1) ^ 2 * B = ((b : ℤ) + 1) * s ^ 2 * (s : ℤ) ^ b - ((b : ℤ) + 2) * s * (s : ℤ) ^ b + 1)
    (hBge : 2 * s + 1 ≤ B) (hP : P.Prime) (hA1 : 1 + 2 * r = P * w1) (hB1 : B = Q * w2)
    (heq : (2 * (1 + 2 * r) + w1) * (2 * B + w2) = K * r * s ^ b) : False := by
  have hK0 : 0 < K := by omega
  have hKo : K % 2 = 1 := by omega
  have hw2 : 0 < w2 := by
    rcases Nat.eq_zero_or_pos w2 with h | h
    · rw [h, mul_zero, zero_dvd_iff] at hw; omega
    · exact h
  have hw1 : 0 < w1 := by
    rcases Nat.eq_zero_or_pos w1 with h | h
    · rw [h, zero_mul, zero_dvd_iff] at hw; omega
    · exact h
  have hw1d : w1 ∣ K := Dvd.dvd.trans (Dvd.intro w2 rfl) hw
  have hw2d : w2 ∣ K := Dvd.dvd.trans (Dvd.intro_left w1 rfl) hw
  have hw1K : w1 ≤ K := Nat.le_of_dvd hK0 hw1d
  have hw2K : w2 ≤ K := Nat.le_of_dvd hK0 hw2d
  obtain ⟨M, hM⟩ := hBm
  have hv0 : 0 < s ^ b := pow_pos hs.pos b
  by_cases hrX : r ∣ 2 * (1 + 2 * r) + w1
  · -- Case B: `w₁ = K`, `r = K + 2`, `w₂ = 1`, `X = 5 r`
    have h2 : r ∣ 2 + w1 := by
      have e : 2 * (1 + 2 * r) + w1 = r * 4 + (2 + w1) := by ring
      rw [e] at hrX
      exact (Nat.dvd_add_right (dvd_mul_right r 4)).mp hrX
    obtain ⟨hw1e, hre⟩ := forced r w1 K hKo (by omega) hw1d hrK hw1K h2
    have hw2e : w2 = 1 := by
      have h : w1 * w2 ∣ w1 * 1 := Dvd.dvd.trans hw ⟨1, by rw [hw1e]⟩
      exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hw1 h)
    subst hw2e
    have e5 : 5 * (2 * B + 1) = K * s ^ b := by
      have h : r * (5 * (2 * B + 1)) = r * (K * s ^ b) := by
        have e : 2 * (1 + 2 * r) + w1 = 5 * r := by rw [hw1e]; omega
        rw [e] at heq
        calc r * (5 * (2 * B + 1)) = 5 * r * (2 * B + 1) := by ring
          _ = K * r * s ^ b := heq
          _ = r * (K * s ^ b) := by ring
      exact Nat.eq_of_mul_eq_mul_left hr.pos h
    have hsd : s ∣ 5 * (2 * B + 1) := by
      rw [e5]; exact Dvd.dvd.mul_left (dvd_pow_self s (by omega)) K
    rcases (Nat.Prime.dvd_mul hs).mp hsd with h5 | h5
    · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) (dvd_two_add s B 1 M hM h5); omega
  by_cases hsY : s ∣ 2 * B + w2
  · -- Case B': `w₂ = K`, `s = K + 2`, `w₁ = 1`; `X (2 Q + 1) = r s^b`, so `X = 4 r + 3` is a power of `s`
    have h2 : s ∣ 2 + w2 := by
      have := dvd_two_add s B w2 M hM hsY
      rwa [Nat.add_comm] at this
    obtain ⟨hw2e, hse⟩ := forced s w2 K hKo (by omega) hw2d hsK hw2K h2
    have hw1e : w1 = 1 := by
      have h : w1 * w2 ∣ 1 * w2 := Dvd.dvd.trans hw ⟨1, by rw [hw2e, one_mul, mul_one]⟩
      exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hw2 h)
    subst hw1e
    rw [mul_one] at hA1
    have e1 : (2 * (1 + 2 * r) + 1) * (2 * Q + 1) = r * s ^ b := by
      have h : K * ((2 * (1 + 2 * r) + 1) * (2 * Q + 1)) = K * (r * s ^ b) := by
        have e : 2 * B + w2 = K * (2 * Q + 1) := by rw [hB1, hw2e]; ring
        rw [e] at heq
        calc K * ((2 * (1 + 2 * r) + 1) * (2 * Q + 1)) = (2 * (1 + 2 * r) + 1) * (K * (2 * Q + 1)) := by ring
          _ = K * r * s ^ b := heq
          _ = K * (r * s ^ b) := by ring
      exact Nat.eq_of_mul_eq_mul_left hK0 h
    have hcop : Nat.Coprime (2 * (1 + 2 * r) + 1) r := by
      rw [Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd hr).mpr hrX
    have hXs : 2 * (1 + 2 * r) + 1 ∣ s ^ b := hcop.dvd_of_dvd_mul_left ⟨2 * Q + 1, e1.symm⟩
    obtain ⟨j, hj, hjX⟩ := (Nat.dvd_prime_pow hs).mp hXs
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · rw [pow_zero] at hjX; omega
      · rw [pow_one] at hjX; omega
    · have hso : Odd s := hs.odd_of_ne_two (by omega)
      exact not_prime_of_pow s j P (by omega) hso hj2 (by rw [← hjX, ← hA1]) hP
  · -- Case A
    have hrY : r ∣ 2 * B + w2 := by
      have h1 : r ∣ (2 * (1 + 2 * r) + w1) * (2 * B + w2) := by rw [heq]; exact ⟨K * s ^ b, by ring⟩
      rcases (Nat.Prime.dvd_mul hr).mp h1 with h | h
      · exact absurd h hrX
      · exact h
    obtain ⟨y, hy⟩ := hrY
    have hvX : s ^ b ∣ 2 * (1 + 2 * r) + w1 := by
      have hcop : Nat.Coprime (s ^ b) (2 * B + w2) :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsY)
      have h1 : s ^ b ∣ (2 * B + w2) * (2 * (1 + 2 * r) + w1) := by
        rw [mul_comm, heq]; exact ⟨K * r, by ring⟩
      exact hcop.dvd_of_dvd_mul_left h1
    obtain ⟨x, hx⟩ := hvX
    have hxy : x * y = K := by
      have h1 : (r * s ^ b) * (x * y) = (r * s ^ b) * K := by
        have e : (2 * (1 + 2 * r) + w1) * (2 * B + w2) = (r * s ^ b) * (x * y) := by rw [hx, hy]; ring
        rw [← e, heq]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hr.pos hv0) h1
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · rw [h, zero_mul] at hxy; omega
      · exact h
    have hyK : y ≤ K := (Nat.le_mul_of_pos_left y hx0).trans hxy.le
    have hmain : K * s ^ b = 4 * (2 * B + w2) + y * (2 + w1) := by
      have h2 : y * (2 * (1 + 2 * r) + w1) = 4 * (r * y) + y * (2 + w1) := by ring
      have h3 : y * (s ^ b * x) = K * s ^ b := by rw [← hxy]; ring
      rw [hx, ← hy] at h2
      linarith
    set v : ℤ := ((s : ℤ)) ^ b with hvdef
    have hvZ : ((s ^ b : ℕ) : ℤ) = v := by rw [hvdef]; push_cast; rfl
    have hmainZ : (K : ℤ) * v = 4 * (2 * (B : ℤ) + w2) + y * (2 + w1) := by
      have : ((K * s ^ b : ℕ) : ℤ) = ((4 * (2 * B + w2) + y * (2 + w1) : ℕ) : ℤ) := by rw [hmain]
      push_cast at this
      rw [← hvZ]; push_cast; linarith
    have hKZ : (K : ℤ) = 8 * (b : ℤ) + 9 := by rw [hK]; push_cast; ring
    have hD : ((s : ℤ) - 1) ^ 2 * (4 * w2 + y * (2 + w1)) =
        v * (((s : ℤ) - 1) * ((s : ℤ) - 8 * b - 1) + 8) - 8 := by
      rw [hKZ] at hmainZ
      linear_combination (-((s : ℤ) - 1) ^ 2) * hmainZ - 8 * hB
    have hv4 : (s : ℤ) ^ 4 ≤ v := pow_le_pow_right₀ (by exact_mod_cast hs.one_lt.le) hb
    have hyZ : (y : ℤ) ≤ K := by exact_mod_cast hyK
    have hw1Z : (w1 : ℤ) ≤ K := by exact_mod_cast hw1K
    have hw2Z : (w2 : ℤ) ≤ K := by exact_mod_cast hw2K
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have hy2 : (y : ℤ) * (2 + w1) ≤ K * (K + 2) :=
      mul_le_mul hyZ (by linarith) (by positivity) (by positivity)
    refine sizeA (s : ℤ) (b : ℤ) v (4 * w2 + y * (2 + w1)) (K : ℤ) hKZ (by exact_mod_cast hb) ?_ hv4
      (by positivity) (by nlinarith) hD
    have : ((4 * b + 5 : ℕ) : ℤ) ≤ (s : ℤ) := by exact_mod_cast (by omega : 4 * b + 5 ≤ s)
    push_cast at this; linarith

/-- Two numbers above `K`, both divisible by `ℓ`, whose product divides `K ℓ o`. -/
theorem two_same (K l o X Y : ℕ) (hl : l.Prime) (ho : o.Prime) (hlo : l ≠ o) (hK : Odd K)
    (hKl : K < 2 * l) (hX : K < X) (hY : K < Y) (hlX : l ∣ X) (hlY : l ∣ Y)
    (hdvd : X * Y ∣ K * (l * o)) : False := by
  obtain ⟨x, rfl⟩ := hlX
  obtain ⟨y, rfl⟩ := hlY
  have h1 : l * (x * y) ∣ K * o := by
    have e1 : l * x * (l * y) = l * (l * (x * y)) := by ring
    have e2 : K * (l * o) = l * (K * o) := by ring
    rw [e1, e2] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left hl.pos hdvd
  have hlK : l ∣ K := by
    have : l ∣ K * o := (Dvd.intro _ rfl).trans h1
    rcases (Nat.Prime.dvd_mul hl).mp this with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl ho).mp h) hlo
  obtain ⟨c, hc⟩ := hlK
  have hl2 := hl.two_le
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · subst hc; rw [mul_zero] at hK; exact absurd hK (by decide)
    · rfl
    · exfalso; rw [hc] at hKl; nlinarith
  subst hc1
  rw [mul_one] at hc
  subst hc
  have h2 : x * y ∣ o := Nat.dvd_of_mul_dvd_mul_left hl.pos h1
  have hx : 1 < x := by
    by_contra h; push Not at h; interval_cases x <;> omega
  have hy : 1 < y := by
    by_contra h; push Not at h; interval_cases y <;> omega
  rcases (Nat.dvd_prime ho).mp h2 with h | h
  · have : 1 < x * y := Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl hx⟩
    omega
  · exact Nat.not_prime_mul (by omega) (by omega) (h ▸ ho)

lemma F_split (m r : ℕ) (hr : r.Prime) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, d * d.divisors.card) =
      (∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card) *
        (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card) := by
  have hcop : (r ^ m.factorization r).Coprime (m / r ^ m.factorization r) :=
    (Nat.coprime_ordCompl hr hm).pow_left _
  have h := full_mul hcop
  rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd m r)] at h

lemma F_pp_not_dvd (r e : ℕ) (hr : r.Prime) :
    ¬ r ∣ ∑ d ∈ (r ^ e).divisors, d * d.divisors.card := by
  rw [full_prime_pow hr]
  obtain ⟨M, hM⟩ := sum_mod_r r e
  rw [hM]
  intro h
  have h1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_right r M)).mp h
  exact hr.one_lt.ne' (Nat.dvd_one.mp h1)

theorem F_pow_ge (r e : ℕ) (hr : r.Prime) (he : 0 < e) :
    2 * r + 1 ≤ ∑ d ∈ (r ^ e).divisors, d * d.divisors.card := by
  rw [full_prime_pow hr]
  have hsub : Finset.range 2 ⊆ Finset.range (e + 1) := Finset.range_subset_range.mpr (by omega)
  have h2 : ∑ j ∈ Finset.range 2, (j + 1) * r ^ j = 2 * r + 1 := by
    simp [Finset.sum_range_succ]; ring
  rw [← h2]
  exact Finset.sum_le_sum_of_subset hsub

/-- The exponent-`1` family: `ω(m) = 2`, `gcd(m, F m) = 1`, exponents `≡ 0, 1 (mod 4)`, one exponent equal to `1`. -/
theorem no_solution_exp1 (m p q : ℕ)
    (hsp : ∀ r ∈ m.primeFactors, ¬ r ∣ (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card))
    (hsq : ¬ Squarefree m) (hcard : m.primeFactors.card = 2)
    (hrm : ∀ r ∈ m.primeFactors, 2 * m.divisors.card < r)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hτp : 2 * m.divisors.card < p) (hτq : 2 * m.divisors.card < q)
    (hmod : ∀ r ∈ m.primeFactors, m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)
    (hE1 : ∃ r ∈ m.primeFactors, m.factorization r < 2) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  intro hsol
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
  -- `F m` is coprime to `m`, so it divides `K p q`
  have hcop : Nat.Coprime m (∑ d ∈ m.divisors, d * d.divisors.card) := by
    apply Nat.coprime_of_dvd
    intro k hk hkm hkF
    have hkmem : k ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkm, hm0.ne'⟩
    rw [F_split m k hk hm0.ne'] at hkF
    rcases (Nat.Prime.dvd_mul hk).mp hkF with h | h
    · exact F_pp_not_dvd k _ hk h
    · exact hsp k hkmem h
  have hdvd : (∑ d ∈ m.divisors, d * d.divisors.card) ∣ (4 * m.divisors.card + 1) * (p * q) := by
    have h1 : (∑ d ∈ m.divisors, d * d.divisors.card) ∣ (4 * m.divisors.card + 1) * (p * q) * m := by
      refine ⟨(2 * p + 1) * (2 * q + 1), ?_⟩
      symm; rw [← mul_assoc, hsol]; ring
    exact hcop.symm.dvd_of_dvd_mul_right h1
  -- the two primes
  obtain ⟨r, s, hrs, hpf⟩ := Finset.card_eq_two.mp hcard
  have hrmem : r ∈ m.primeFactors := by rw [hpf]; simp
  have hsmem : s ∈ m.primeFactors := by rw [hpf]; simp
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have hs := Nat.prime_of_mem_primeFactors hsmem
  have hτ : m.divisors.card = (m.factorization r + 1) * (m.factorization s + 1) := by
    rw [Nat.card_divisors hm0.ne', hpf, Finset.prod_pair hrs]
  have hmrs : m = r ^ m.factorization r * s ^ m.factorization s := by
    have h := Nat.prod_factorization_pow_eq_self hm0.ne'
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hrs] at h
    exact h.symm
  have hFm : (∑ d ∈ m.divisors, d * d.divisors.card) =
      (∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card) *
        (∑ d ∈ (s ^ m.factorization s).divisors, d * d.divisors.card) := by
    have hc : (r ^ m.factorization r).Coprime (s ^ m.factorization s) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hs).mpr hrs)
    have h := full_mul hc
    rwa [← hmrs] at h
  have ha : 0 < m.factorization r := hr.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hrmem)
  have hb : 0 < m.factorization s := hs.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hsmem)
  have hab : 2 ≤ m.factorization r ∨ 2 ≤ m.factorization s := by
    by_contra h
    push Not at h
    apply hsq
    have e : m = r * s := by
      rw [hmrs, show m.factorization r = 1 by omega, show m.factorization s = 1 by omega, pow_one, pow_one]
    rw [e]
    exact Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hr hs).mpr hrs, hr.prime.squarefree, hs.prime.squarefree⟩
  set a := m.factorization r with hadef
  set b := m.factorization s with hbdef
  set A := ∑ d ∈ (r ^ a).divisors, d * d.divisors.card with hAdef
  set B := ∑ d ∈ (s ^ b).divisors, d * d.divisors.card with hBdef
  set K := 4 * (a + 1) * (b + 1) + 1 with hKdef
  have hKτ : 4 * m.divisors.card + 1 = K := by rw [hτ, hKdef]; ring
  rw [hKτ, hFm] at hdvd
  rw [hKτ, hFm] at hsol
  have hτ2 : 2 * m.divisors.card = 2 * (a + 1) * (b + 1) := by rw [hτ]; ring
  have hrA : K < A := by
    have := F_pow_ge r a hr ha
    have := hrm r hrmem
    omega
  have hsB : K < B := by
    have := F_pow_ge s b hs hb
    have := hrm s hsmem
    omega
  have hKp : K < 2 * p := by omega
  have hKq : K < 2 * q := by omega
  have hKo : Odd K := ⟨2 * (a + 1) * (b + 1), by rw [hKdef]; ring⟩
  have hrK : K < 2 * r := by have := hrm r hrmem; omega
  have hsK : K < 2 * s := by have := hrm s hsmem; omega
  have hma : m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1 := hmod r hrmem
  have hmb : m.factorization s % 4 = 0 ∨ m.factorization s % 4 = 1 := hmod s hsmem
  have hcases : (a = 1 ∧ 4 ≤ b) ∨ (b = 1 ∧ 4 ≤ a) := by
    obtain ⟨t, htm, ht⟩ := hE1
    rw [hpf] at htm
    simp only [Finset.mem_insert, Finset.mem_singleton] at htm
    rcases htm with h | h
    · rw [h] at ht
      left; constructor <;> omega
    · rw [h] at ht
      right; constructor <;> omega
  have hAr : ∃ M, A = r * M + 1 := by rw [hAdef, full_prime_pow hr]; exact sum_mod_r r a
  have hBs : ∃ M, B = s * M + 1 := by rw [hBdef, full_prime_pow hs]; exact sum_mod_r s b
  have hAge : 2 * r + 1 ≤ A := F_pow_ge r a hr ha
  have hBge : 2 * s + 1 ≤ B := F_pow_ge s b hs hb
  have hAc : ((r : ℤ) - 1) ^ 2 * (A : ℤ) =
      ((a : ℤ) + 1) * r ^ 2 * (r : ℤ) ^ a - ((a : ℤ) + 2) * r * (r : ℤ) ^ a + 1 := by
    rw [hAdef, full_prime_pow hr]; exact sum_closed r a
  have hBc : ((s : ℤ) - 1) ^ 2 * (B : ℤ) =
      ((b : ℤ) + 1) * s ^ 2 * (s : ℤ) ^ b - ((b : ℤ) + 2) * s * (s : ℤ) ^ b + 1 := by
    rw [hBdef, full_prime_pow hs]; exact sum_closed s b
  have hA1e : a = 1 → A = 2 * r + 1 := by
    intro h
    rw [hAdef, full_prime_pow hr, h, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hB1e : b = 1 → B = 2 * s + 1 := by
    intro h
    rw [hBdef, full_prime_pow hs, h, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have lab : ∀ Z : ℕ, K < Z → Z ∣ K * (p * q) → p ∣ Z ∨ q ∣ Z := by
    intro Z hZ hZd
    by_contra hcon
    push Not at hcon
    have hcp : Z.Coprime p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hcon.1)
    have hcq : Z.Coprime q := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hcon.2)
    have hZK : Z ∣ K := (Nat.Coprime.mul_right hcp hcq).dvd_of_dvd_mul_right hZd
    exact absurd (Nat.le_of_dvd (by omega) hZK) (by omega)
  have dA : A ∣ K * (p * q) := (Dvd.intro B rfl).trans hdvd
  have dB : B ∣ K * (p * q) := (Dvd.intro_left A rfl).trans hdvd
  have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hE : A * B * (2 * p + 1) * (2 * q + 1) = K * (r ^ a * s ^ b) * p * q := by
    rw [hsol, ← hmrs]
  -- `w₁ w₂ ∣ K` and the pair equation, for either placement of `p`, `q`
  have finish : ∀ (P Q w1 w2 : ℕ), P.Prime → Q.Prime → 0 < P * Q → A = P * w1 → B = Q * w2 →
      A * B * (2 * P + 1) * (2 * Q + 1) = K * (r ^ a * s ^ b) * P * Q → A * B ∣ K * (P * Q) → False := by
    intro P Q w1 w2 hP hQ hPQ hA1 hB1 hE' hd'
    have hw : w1 * w2 ∣ K := by
      have : (P * Q) * (w1 * w2) ∣ (P * Q) * K := by
        have e1 : A * B = (P * Q) * (w1 * w2) := by rw [hA1, hB1]; ring
        have e2 : K * (P * Q) = (P * Q) * K := by ring
        rw [← e1, ← e2]; exact hd'
      exact Nat.dvd_of_mul_dvd_mul_left hPQ this
    have heq' : (2 * A + w1) * (2 * B + w2) = K * r ^ a * s ^ b := by
      have h1 : (P * Q) * ((2 * A + w1) * (2 * B + w2)) = (P * Q) * (K * r ^ a * s ^ b) := by
        have e : (P * Q) * ((2 * A + w1) * (2 * B + w2)) = A * B * (2 * P + 1) * (2 * Q + 1) := by
          rw [hA1, hB1]; ring
        rw [e, hE']; ring
      exact Nat.eq_of_mul_eq_mul_left hPQ h1
    rcases hcases with ⟨ha1, hb4⟩ | ⟨hb1, ha4⟩
    · have hAv := hA1e ha1
      refine one_case_small r s b B P Q w1 w2 K (by rw [hKdef, ha1]; ring) hr hs hb4 hw hrK hsK
        hBs hBc hBge hP (by rw [← hA1, hAv]; ring) hB1 ?_
      have h3 := heq'
      rw [hAv, ha1, pow_one] at h3
      calc (2 * (1 + 2 * r) + w1) * (2 * B + w2) = (2 * (2 * r + 1) + w1) * (2 * B + w2) := by ring
        _ = K * r * s ^ b := h3
    · have hBv := hB1e hb1
      refine one_case_small s r a A Q P w2 w1 K (by rw [hKdef, hb1]; ring) hs hr ha4
        (by rw [mul_comm]; exact hw) hsK hrK hAr hAc hAge hQ (by rw [← hB1, hBv]; ring) hA1 ?_
      have h3 := heq'
      rw [hBv, hb1, pow_one] at h3
      calc (2 * (1 + 2 * s) + w2) * (2 * A + w1) = (2 * A + w1) * (2 * (2 * s + 1) + w2) := by ring
        _ = K * r ^ a * s := h3
        _ = K * s * r ^ a := by ring
  rcases lab A hrA dA with hpA | hqA <;> rcases lab B hsB dB with hpB | hqB
  · exact two_same K p q A B hp hq hpq hKo hKp hrA hsB hpA hpB hdvd
  · obtain ⟨w1, hw1⟩ := hpA
    obtain ⟨w2, hw2⟩ := hqB
    exact finish p q w1 w2 hp hq hpq0 hw1 hw2 hE hdvd
  · obtain ⟨w1, hw1⟩ := hqA
    obtain ⟨w2, hw2⟩ := hpB
    refine finish q p w1 w2 hq hp (by rw [mul_comm]; exact hpq0) hw1 hw2 (by rw [show K * (r ^ a * s ^ b) * q * p = K * (r ^ a * s ^ b) * p * q by ring, ← hE]; ring) ?_
    rw [mul_comm q p]; exact hdvd
  · exact two_same K q p A B hq hp hpq.symm hKo hKq hrA hsB hqA hqB (by rw [mul_comm q p]; exact hdvd)

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1 outside the exponent-`1` family, with every
prime of `m` at most `4K`. -/
def H1 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∀ r ∈ m.primeFactors, ¬ r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → m.primeFactors.card = 2 →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * K * (e + 1) * s * (F s) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ F s → m = r ^ e * s →
    16 * (e + 1) * (K * s) * (4 * F s) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * (K * s) ^ 2 *
      (4 * F s) * r ^ 6 * r ^ (c + 1)) →
  ¬ (∀ r ∈ m.primeFactors, 4 * K < r) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ F s →
    t * (K * s) < 8 * t * (F s) +
      (2 * K * s * (K * s +
        4 * F s) + 4 * F s)) →
  ¬ K.Prime →
  (∀ r ∈ m.primeFactors, 2 ≤ m.factorization r) →
  (∀ r ∈ m.primeFactors, r ≤ 4 * K) →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1 outside the exponent-`1` family, with some
prime of `m` above `4K`. -/
def H2 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∀ r ∈ m.primeFactors, ¬ r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → m.primeFactors.card = 2 →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * K * (e + 1) * s * (F s) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ F s → m = r ^ e * s →
    16 * (e + 1) * (K * s) * (4 * F s) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * (K * s) ^ 2 *
      (4 * F s) * r ^ 6 * r ^ (c + 1)) →
  ¬ (∀ r ∈ m.primeFactors, 4 * K < r) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ F s →
    t * (K * s) < 8 * t * (F s) +
      (2 * K * s * (K * s +
        4 * F s) + 4 * F s)) →
  ¬ K.Prime →
  (∀ r ∈ m.primeFactors, 2 ≤ m.factorization r) →
  (∃ r ∈ m.primeFactors, 4 * K < r) →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m p q K F h4 h8 h7 hsp hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hnot hfam hK
  by_cases hE : ∃ r ∈ m.primeFactors, m.factorization r < 2
  · exact no_solution_exp1 m p q hsp hsq hcard (fun r hr => (hrm r hr).1) hp hq hpq hτp hτq
      (fun r hr => (hrm r hr).2) hE
  push Not at hE
  by_cases hB : ∀ r ∈ m.primeFactors, r ≤ 4 * K
  · exact h1 m p q h4 h8 h7 hsp hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hnot hfam hK hE hB
  push Not at hB
  exact h2 m p q h4 h8 h7 hsp hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hnot hfam hK hE hB

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
