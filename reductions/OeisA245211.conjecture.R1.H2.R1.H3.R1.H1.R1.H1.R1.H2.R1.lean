import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2 (`n = m p q`, `m = r^a s^b` with two primes,
`gcd(m, F m) > 1`, some prime of `m` at most `4K`, `K = 4 (a+1)(b+1) + 1`). Removes the unconditional infinite
family: **a prime `s` of `m` above `4K² + 2` (above `4K³` when its exponent `b` is `4`) with `s ∤ F(r^a)` and
`r ∥ F(s^b)`** (then `r ≤ 4K`; exponents are `≡ 0, 1 (mod 4)`, so `b = 1` or `b ≥ 4`, and `a ≥ 4` if `b = 1`). Write `F(s^b) = r B'`. As `F(t^e) ≡ 1 (mod t)`, `F(r^a) B'` is
coprime to `m` and divides `K p q`; both exceed `K`, so `F(r^a) = P w₁`, `B' = Q w₂`, `{P, Q} = {p, q}`,
`w₁ w₂ ∣ K`, and `X Y = K r^(a-1) s^b` with `X = 2 F(r^a) + w₁`, `Y = 2 B' + w₂`.
`s ∣ Y` would give `s ∣ r Y ≡ 2 + w₂ r (mod s)`, but `2 + w₂ r ≤ 4K² + 2 < s`. `r ∣ X` forces `r ∣ w₁ + 2`, so
`w₁ = K`, `r = K + 2`, `w₂ = 1`, and `Y = 2Q + 1` divides `r^(a-1)`: a power `r^j` with `j ≥ 2` (then `Q` is
composite) or `Y ≤ r`, too small. Otherwise `X = x s^b`, `Y = y r^(a-1)`, `x y = K`: the pair system
`x V = 2 F(r^a) + w₁`, `y U = 2 F(s^b) + w₂ r` (`U = r^a`, `V = s^b`) is linear in `U`, `V` with determinant `-1`,
and solving it gives `V δ = M_V` with an integer `δ ≥ 1`, so `s^b ≤ M_V ≤ 80 K⁵ s²`, false for `b ≥ 5` (as
`s > 4K²`) and for `b = 4` (as `s > 4K³`). For `b = 1` (`K = 8a + 9`, `F(s) = 2s + 1`) the system gives
`r^a ((r-1)(r-8a-1) + 8) = 8 + C (r-1)²` with `0 ≤ C = 4w₁ + 2x + x w₂ r ≤ 6K + K² r`: negative left side for
`r ≤ 8a`, `8(r^a - 1) = C (r-1)²` too big for `r = 8a + 1` (`r = 33` is not prime), and `r^a ≤ C (r-1)` false
for `r ≥ 8a + 2`.
The rest is split by every prime of `m` at most `4K² + 2` (H1) and some prime above `4K² + 2` outside the family
(H2).
-/

open Finset

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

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


/- The δ argument (case `r ∤ X`, `s ∤ Y`). -/

/-- Writing `U = r^a`, `V = s^b`, the pair system `x V = 2 F(r^a) + w₁`, `y U = 2 F(s^b) + w₂` with `x y = K`
is linear in `U`, `V` with determinant `-1`; solving it gives `U δ = M_U` with an integer `δ`. -/
theorem delta_U (r s a b U V A B w1 w2 x y K : ℤ)
    (hK : K = 4 * (a + 1) * (b + 1) + 1) (hxy : x * y = K)
    (eX : 2 * A + w1 = x * V) (eY : 2 * B + w2 = y * U)
    (hAc : (r - 1) ^ 2 * A = (a + 1) * r ^ 2 * U - (a + 2) * r * U + 1)
    (hBc : (s - 1) ^ 2 * B = (b + 1) * s ^ 2 * V - (b + 2) * s * V + 1) :
    U * ((r - 1) ^ 2 * (s - 1) ^ 2 - 4 * (b + 1) * (a * (r - 1) - 1) * (s - 1) ^ 2
        - 4 * (a + 1) * (b * (s - 1) - 1) * (r - 1) ^ 2 - 4 * (a * (r - 1) - 1) * (b * (s - 1) - 1))
      = 2 * (b + 1) * (2 + w1 * (r - 1) ^ 2) * (s - 1) ^ 2 + x * (r - 1) ^ 2 * (2 + w2 * (s - 1) ^ 2)
        + 2 * (b * (s - 1) - 1) * (2 + w1 * (r - 1) ^ 2) := by
  linear_combination (2 * (2 * (b + 1) * (s - 1) ^ 2 + 2 * (b * (s - 1) - 1))) * hAc
    - ((2 * (b + 1) * (s - 1) ^ 2 + 2 * (b * (s - 1) - 1)) * (r - 1) ^ 2) * eX
    + (2 * x * (r - 1) ^ 2) * hBc - (x * (r - 1) ^ 2 * (s - 1) ^ 2) * eY
    - ((r - 1) ^ 2 * (s - 1) ^ 2 * U) * hxy - ((r - 1) ^ 2 * (s - 1) ^ 2 * U) * hK

/-- The same for `V` (the roles of `r` and `s` swapped). -/
theorem delta_V (r s a b U V A B w1 w2 x y K : ℤ)
    (hK : K = 4 * (a + 1) * (b + 1) + 1) (hxy : x * y = K)
    (eX : 2 * A + w1 = x * V) (eY : 2 * B + w2 = y * U)
    (hAc : (r - 1) ^ 2 * A = (a + 1) * r ^ 2 * U - (a + 2) * r * U + 1)
    (hBc : (s - 1) ^ 2 * B = (b + 1) * s ^ 2 * V - (b + 2) * s * V + 1) :
    V * ((r - 1) ^ 2 * (s - 1) ^ 2 - 4 * (b + 1) * (a * (r - 1) - 1) * (s - 1) ^ 2
        - 4 * (a + 1) * (b * (s - 1) - 1) * (r - 1) ^ 2 - 4 * (a * (r - 1) - 1) * (b * (s - 1) - 1))
      = 2 * (a + 1) * (2 + w2 * (s - 1) ^ 2) * (r - 1) ^ 2 + y * (s - 1) ^ 2 * (2 + w1 * (r - 1) ^ 2)
        + 2 * (a * (r - 1) - 1) * (2 + w2 * (s - 1) ^ 2) := by
  linear_combination (2 * (2 * (a + 1) * (r - 1) ^ 2 + 2 * (a * (r - 1) - 1))) * hBc
    - ((2 * (a + 1) * (r - 1) ^ 2 + 2 * (a * (r - 1) - 1)) * (s - 1) ^ 2) * eY
    + (2 * y * (s - 1) ^ 2) * hAc - (y * (r - 1) ^ 2 * (s - 1) ^ 2) * eX
    - ((r - 1) ^ 2 * (s - 1) ^ 2 * V) * hxy - ((r - 1) ^ 2 * (s - 1) ^ 2 * V) * hK

/-- `M_U > 0`. -/
theorem M_pos (R S b w1 w2 x : ℤ) (hR : 1 ≤ R) (hS : 1 ≤ S) (hb : 1 ≤ b) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hx : 0 ≤ x) :
    0 < 2 * (b + 1) * (2 + w1 * R ^ 2) * S ^ 2 + x * R ^ 2 * (2 + w2 * S ^ 2)
        + 2 * (b * S - 1) * (2 + w1 * R ^ 2) := by
  have h1 : 0 < 2 + w1 * R ^ 2 := by linarith [mul_nonneg hw1 (sq_nonneg R)]
  have h2 : 0 < 2 + w2 * S ^ 2 := by linarith [mul_nonneg hw2 (sq_nonneg S)]
  have h3 : 0 ≤ b * S - 1 := by nlinarith
  have t1 : 0 < 2 * (b + 1) * (2 + w1 * R ^ 2) * S ^ 2 :=
    mul_pos (mul_pos (by linarith) h1) (pow_pos (by linarith) 2)
  have t2 : 0 ≤ x * R ^ 2 * (2 + w2 * S ^ 2) := mul_nonneg (mul_nonneg hx (sq_nonneg R)) h2.le
  have t3 : 0 ≤ 2 * (b * S - 1) * (2 + w1 * R ^ 2) := mul_nonneg (mul_nonneg (by norm_num) h3) h1.le
  linarith

/-- The bound behind `M_U`, for any nonnegative `w₁`, `w₂`, `x`. -/
theorem M_bound_gen (R S r s b w1 w2 x : ℤ) (hR1 : 1 ≤ R) (hRr : R ≤ r) (hS1 : 1 ≤ S) (hSs : S ≤ s)
    (hb : 1 ≤ b) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hx : 0 ≤ x) :
    2 * (b + 1) * (2 + w1 * R ^ 2) * S ^ 2 + x * R ^ 2 * (2 + w2 * S ^ 2)
        + 2 * (b * S - 1) * (2 + w1 * R ^ 2) ≤ ((w1 + 2) * (4 * b + 2) + x * (w2 + 2)) * (r ^ 2 * s ^ 2) := by
  have hR2 : R ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hRr 2
  have hS2 : S ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) hSs 2
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hP1 : 2 + w1 * R ^ 2 ≤ (w1 + 2) * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hR2 hw1
    nlinarith
  have hP1n : 0 ≤ 2 + w1 * R ^ 2 := by linarith [mul_nonneg hw1 (sq_nonneg R)]
  have hP2 : 2 + w2 * S ^ 2 ≤ (w2 + 2) * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS2 hw2
    nlinarith
  have hP2n : 0 ≤ 2 + w2 * S ^ 2 := by linarith [mul_nonneg hw2 (sq_nonneg S)]
  have hbS : 0 ≤ b * S - 1 := by nlinarith
  have hss : s ≤ s ^ 2 := by nlinarith
  have hbS' : b * S - 1 ≤ b * s ^ 2 := by
    have : b * S ≤ b * s ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have t1 : 2 * (b + 1) * (2 + w1 * R ^ 2) * S ^ 2 ≤ 2 * (b + 1) * ((w1 + 2) * r ^ 2) * s ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hP1 (by linarith)) hS2 (sq_nonneg S)
      (mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg r)))
  have t2 : x * R ^ 2 * (2 + w2 * S ^ 2) ≤ x * r ^ 2 * ((w2 + 2) * s ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR2 hx) hP2 hP2n (mul_nonneg hx (sq_nonneg r))
  have t3 : 2 * (b * S - 1) * (2 + w1 * R ^ 2) ≤ 2 * (b * s ^ 2) * ((w1 + 2) * r ^ 2) :=
    mul_le_mul (by linarith) hP1 hP1n (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg s)))
  calc 2 * (b + 1) * (2 + w1 * R ^ 2) * S ^ 2 + x * R ^ 2 * (2 + w2 * S ^ 2)
        + 2 * (b * S - 1) * (2 + w1 * R ^ 2)
      ≤ 2 * (b + 1) * ((w1 + 2) * r ^ 2) * s ^ 2 + x * r ^ 2 * ((w2 + 2) * s ^ 2)
        + 2 * (b * s ^ 2) * ((w1 + 2) * r ^ 2) := by linarith
    _ = ((w1 + 2) * (4 * b + 2) + x * (w2 + 2)) * (r ^ 2 * s ^ 2) := by ring

/-- Case A of the pair system with `w₂ r` in place of `w₂` (`x V = 2 F(r^a) + w₁`, `y U = 2 F(s^b) + w₂ r`,
`x y = K`): the δ identity for `V` gives `V ≤ M_V ≤ 80 K⁵ s²` when `r ≤ 4K`. -/
theorem caseA_V (r s a b U V A B w1 w2 x y K : ℤ) (hr : 2 ≤ r) (hs : 2 ≤ s) (ha : 1 ≤ a)
    (hV : 0 < V) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hy : 0 ≤ y)
    (hw1K : w1 ≤ K) (hw2K : w2 ≤ K) (hyK : y ≤ K) (haK : 4 * a + 2 ≤ K) (hr4 : r ≤ 4 * K) (hK3 : 3 ≤ K)
    (hK : K = 4 * (a + 1) * (b + 1) + 1) (hxy : x * y = K)
    (eX : 2 * A + w1 = x * V) (eY : 2 * B + w2 * r = y * U)
    (hAc : (r - 1) ^ 2 * A = (a + 1) * r ^ 2 * U - (a + 2) * r * U + 1)
    (hBc : (s - 1) ^ 2 * B = (b + 1) * s ^ 2 * V - (b + 2) * s * V + 1) :
    V ≤ 80 * K ^ 5 * s ^ 2 := by
  have hdV := delta_V r s a b U V A B w1 (w2 * r) x y K hK hxy eX eY hAc hBc
  generalize hδ : (r - 1) ^ 2 * (s - 1) ^ 2 - 4 * (b + 1) * (a * (r - 1) - 1) * (s - 1) ^ 2
        - 4 * (a + 1) * (b * (s - 1) - 1) * (r - 1) ^ 2 - 4 * (a * (r - 1) - 1) * (b * (s - 1) - 1) = δ
    at hdV
  have hW : 0 ≤ w2 * r := mul_nonneg hw2 (by linarith)
  have hMV := M_pos (s - 1) (r - 1) a (w2 * r) w1 y (by linarith) (by linarith) ha hW hw1 hy
  have hBV := M_bound_gen (s - 1) (r - 1) s r a (w2 * r) w1 y (by linarith) (by linarith) (by linarith)
    (by linarith) ha hW hw1 hy
  generalize hMVd : 2 * (a + 1) * (2 + w2 * r * (s - 1) ^ 2) * (r - 1) ^ 2
        + y * (s - 1) ^ 2 * (2 + w1 * (r - 1) ^ 2)
        + 2 * (a * (r - 1) - 1) * (2 + w2 * r * (s - 1) ^ 2) = MV at hdV hMV hBV
  have hδ1 : 1 ≤ δ := by
    by_contra h
    push Not at h
    have : V * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hV.le (by linarith)
    linarith
  have hVM : V ≤ MV := by
    have : V * 1 ≤ V * δ := mul_le_mul_of_nonneg_left hδ1 hV.le
    linarith
  have hK0 : 0 ≤ K := by linarith
  have u1 : w2 * r ≤ K * (4 * K) := mul_le_mul hw2K hr4 (by linarith) hK0
  have u2 : (w2 * r + 2) * (4 * a + 2) ≤ (K * (4 * K) + 2) * K :=
    mul_le_mul (by linarith) haK (by linarith) (by nlinarith)
  have u3 : y * (w1 + 2) ≤ K * (K + 2) := mul_le_mul hyK (by linarith) (by linarith) hK0
  have hk : K ^ 2 + 4 * K ≤ K ^ 3 := by
    have h1 : 0 ≤ K * (K - 3) := mul_nonneg hK0 (by linarith)
    have h2 : 0 ≤ K * (K * (K - 3)) := mul_nonneg hK0 h1
    have h3 : 0 ≤ K * (2 * K - 4) := mul_nonneg hK0 (by linarith)
    have e : K ^ 3 - (K ^ 2 + 4 * K) = K * (K * (K - 3)) + K * (2 * K - 4) := by ring
    linarith
  have u4 : (w2 * r + 2) * (4 * a + 2) + y * (w1 + 2) ≤ 5 * K ^ 3 := by
    have e1 : (K * (4 * K) + 2) * K = 4 * K ^ 3 + 2 * K := by ring
    have e2 : K * (K + 2) = K ^ 2 + 2 * K := by ring
    linarith
  have u5 : s ^ 2 * r ^ 2 ≤ s ^ 2 * (16 * K ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
    have h1 : r ^ 2 ≤ (4 * K) ^ 2 := pow_le_pow_left₀ (by linarith) hr4 2
    have e : (4 * K) ^ 2 = 16 * K ^ 2 := by ring
    linarith
  have u6 : 0 ≤ s ^ 2 * r ^ 2 := mul_nonneg (sq_nonneg s) (sq_nonneg r)
  calc V ≤ MV := hVM
    _ ≤ ((w2 * r + 2) * (4 * a + 2) + y * (w1 + 2)) * (s ^ 2 * r ^ 2) := hBV
    _ ≤ (5 * K ^ 3) * (s ^ 2 * (16 * K ^ 2)) :=
        mul_le_mul u4 u5 u6 (by positivity)
    _ = 80 * K ^ 5 * s ^ 2 := by ring

/-- `s^b ≤ 80 K⁵ s²` is impossible for `s > 4K² + 2` with `b ≥ 5`, or with `b = 4` and `s > 4K³`. -/
theorem final_gcd (s K : ℤ) (b : ℕ) (hK : 5 < K) (hb : 4 ≤ b) (hs : 4 * K ^ 2 + 2 < s)
    (hb4 : b = 4 → 4 * K ^ 3 < s) (h : s ^ b ≤ 80 * K ^ 5 * s ^ 2) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  rw [pow_add] at h
  have hs0 : 0 < s := by nlinarith
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 : s ^ c ≤ 80 * K ^ 5 := by
    have : s ^ c * s ^ 2 ≤ (80 * K ^ 5) * s ^ 2 := by linarith
    exact le_of_mul_le_mul_right this hs2
  have hK5 : 0 < K ^ 5 := by positivity
  rcases Nat.lt_or_ge c 3 with hc | hc
  · have hc2 : c = 2 := by omega
    subst hc2
    have h3 := hb4 rfl
    have h4 : (4 * K ^ 3) ^ 2 < s ^ 2 := pow_lt_pow_left₀ h3 (by positivity) (by norm_num)
    have e : (4 * K ^ 3) ^ 2 = 16 * K * K ^ 5 := by ring
    nlinarith
  · have h2 : s ^ 3 ≤ s ^ c := pow_le_pow_right₀ (by linarith) hc
    have h3 : (4 * K ^ 2) ^ 3 < s ^ 3 := pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have e : (4 * K ^ 2) ^ 3 = 64 * K * K ^ 5 := by ring
    nlinarith

/-- `7r⁵ - 16r⁴ - 70r³ - 48r² - 8 > 0` for `r ≥ 41`. -/
theorem polyP (r : ℤ) (hr : 41 ≤ r) : 0 < 7 * r ^ 5 - 16 * r ^ 4 - 70 * r ^ 3 - 48 * r ^ 2 - 8 := by
  obtain ⟨t, rfl⟩ : ∃ t, r = 41 + t := ⟨r - 41, by ring⟩
  have ht : 0 ≤ t := by linarith
  have e : 7 * (41 + t) ^ 5 - 16 * (41 + t) ^ 4 - 70 * (41 + t) ^ 3 - 48 * (41 + t) ^ 2 - 8 =
      760876065 + 94133745 * t + 4654436 * t ^ 2 + 114976 * t ^ 3 + 1419 * t ^ 4 + 7 * t ^ 5 := by ring
  rw [e]; positivity

/-- `r⁵ - r⁴ - 14r³ - 55r² - 42r > 0` for `r ≥ 42`. -/
theorem polyQ (r : ℤ) (hr : 42 ≤ r) : 0 < r ^ 5 - r ^ 4 - 14 * r ^ 3 - 55 * r ^ 2 - 42 * r := by
  obtain ⟨t, rfl⟩ : ∃ t, r = 42 + t := ⟨r - 42, by ring⟩
  have ht : 0 ≤ t := by linarith
  have e : (42 + t) ^ 5 - (42 + t) ^ 4 - 14 * (42 + t) ^ 3 - 55 * (42 + t) ^ 2 - 42 * (42 + t) =
      126443520 + 15183378 * t + 728477 * t ^ 2 + 17458 * t ^ 3 + 209 * t ^ 4 + t ^ 5 := by ring
  rw [e]; positivity

/-- `2r⁴ - 1681r² - 246r > 0` for `r ≥ 35`. -/
theorem polyQ4 (r : ℤ) (hr : 35 ≤ r) : 0 < 2 * r ^ 4 - 1681 * r ^ 2 - 246 * r := by
  obtain ⟨t, rfl⟩ : ∃ t, r = 35 + t := ⟨r - 35, by ring⟩
  have ht : 0 ≤ t := by linarith
  have e : 2 * (35 + t) ^ 4 - 1681 * (35 + t) ^ 2 - 246 * (35 + t) =
      933415 + 225084 * t + 13019 * t ^ 2 + 280 * t ^ 3 + 2 * t ^ 4 := by ring
  rw [e]; positivity

/-- Exponent `1` at `s` (`K = 8a + 9`), case A: `x s = 2 F(r^a) + w₁`, `y U = 2(2s + 1) + w₂ r`, `x y = K` give
`U ((r-1)(r-8a-1) + 8) = 8 + (4w₁ + 2x + x w₂ r)(r-1)²`. -/
theorem exp1_id (r s a U A B w1 w2 x y K : ℤ) (hK : K = 8 * a + 9) (hxy : x * y = K)
    (eX : 2 * A + w1 = x * s) (eY : 2 * B + w2 * r = y * U) (hB : B = 2 * s + 1)
    (hAc : (r - 1) ^ 2 * A = (a + 1) * r ^ 2 * U - (a + 2) * r * U + 1) :
    U * ((r - 1) * (r - 8 * a - 1) + 8) = 8 + (4 * w1 + 2 * x + x * w2 * r) * (r - 1) ^ 2 := by
  linear_combination 8 * hAc - (r - 1) ^ 2 * x * eY + 2 * (r - 1) ^ 2 * x * hB - 4 * (r - 1) ^ 2 * eX
    - (r - 1) ^ 2 * U * hxy - (r - 1) ^ 2 * U * hK

/-- The exponent-`1` identity has no solution with `a ≥ 4`, `U ≥ r^4` (`≥ r^5` if `a ≥ 5`), `r > K/2` odd,
`r ≠ 33` when `a = 4`, `0 ≤ C ≤ 6K + K² r`. -/
theorem exp1_A (r a U C K : ℤ) (ha : 4 ≤ a) (hK : K = 8 * a + 9) (hr : K < 2 * r) (hU4 : r ^ 4 ≤ U)
    (hU5 : 5 ≤ a → r ^ 5 ≤ U) (hro : r % 2 = 1) (h33 : a = 4 → r ≠ 33) (hC0 : 0 ≤ C)
    (hC : C ≤ 6 * K + K ^ 2 * r) (hid : U * ((r - 1) * (r - 8 * a - 1) + 8) = 8 + C * (r - 1) ^ 2) :
    False := by
  have hr20 : 20 < r := by linarith
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU4
  have hr1 : 0 < r - 1 := by linarith
  have hRHS : 0 < 8 + C * (r - 1) ^ 2 := by positivity
  have hK0 : 0 ≤ K := by linarith
  rcases lt_trichotomy (r - 8 * a - 1) 0 with hd | hd | hd
  · have h1 : (r - 1) * (r - 8 * a - 1) ≤ -(r - 1) := by nlinarith
    have h2 : (r - 1) * (r - 8 * a - 1) + 8 < 0 := by linarith
    have : U * ((r - 1) * (r - 8 * a - 1) + 8) < 0 := mul_neg_of_pos_of_neg hU0 h2
    linarith
  · have hra : r = 8 * a + 1 := by linarith
    rw [hd, mul_zero, zero_add] at hid
    rcases eq_or_lt_of_le ha with h4 | h5
    · exact h33 h4.symm (by rw [hra, ← h4]; norm_num)
    · have h5' : 5 ≤ a := by omega
      have hU := hU5 h5'
      have hr41 : 41 ≤ r := by linarith
      have hKr : K = r + 8 := by linarith
      have hsq : (r - 1) ^ 2 ≤ r ^ 2 := by nlinarith
      have hC' : C ≤ 6 * (r + 8) + (r + 8) ^ 2 * r := by rw [← hKr]; exact hC
      have hb1 : C * (r - 1) ^ 2 ≤ (6 * (r + 8) + (r + 8) ^ 2 * r) * r ^ 2 :=
        mul_le_mul hC' hsq (sq_nonneg _) (by positivity)
      have hP := polyP r hr41
      have e : (6 * (r + 8) + (r + 8) ^ 2 * r) * r ^ 2 = r ^ 5 + 16 * r ^ 4 + 70 * r ^ 3 + 48 * r ^ 2 := by
        ring
      linarith
  · have hUd : U * (r - 8 * a - 1) ≤ C * (r - 1) := by
      have h1 : U * (r - 1) * (r - 8 * a - 1) ≤ C * (r - 1) ^ 2 := by
        have e : U * ((r - 1) * (r - 8 * a - 1) + 8) = U * (r - 1) * (r - 8 * a - 1) + 8 * U := by ring
        linarith
      have h2 : (r - 1) * (U * (r - 8 * a - 1)) ≤ (r - 1) * (C * (r - 1)) := by
        have e1 : (r - 1) * (U * (r - 8 * a - 1)) = U * (r - 1) * (r - 8 * a - 1) := by ring
        have e2 : (r - 1) * (C * (r - 1)) = C * (r - 1) ^ 2 := by ring
        rw [e1, e2]; exact h1
      exact le_of_mul_le_mul_left h2 hr1
    rcases eq_or_lt_of_le ha with h4 | h5
    · have hd2 : 2 ≤ r - 8 * a - 1 := by omega
      have hr35 : 35 ≤ r := by omega
      have h1 : 2 * r ^ 4 ≤ U * (r - 8 * a - 1) := by
        have : U * 2 ≤ U * (r - 8 * a - 1) := mul_le_mul_of_nonneg_left hd2 hU0.le
        linarith
      have hC' : C ≤ 246 + 1681 * r := by
        have hK41 : K = 41 := by rw [hK, ← h4]; norm_num
        rw [hK41] at hC; linarith
      have h2 : C * (r - 1) ≤ (246 + 1681 * r) * r :=
        mul_le_mul hC' (by linarith) (by linarith) (by positivity)
      have hQ := polyQ4 r hr35
      have e : (246 + 1681 * r) * r = 1681 * r ^ 2 + 246 * r := by ring
      linarith
    · have h5' : 5 ≤ a := by omega
      have hU := hU5 h5'
      have hr42 : 42 ≤ r := by linarith
      have hKr : K ≤ r + 7 := by linarith
      have hK2 : K ^ 2 ≤ (r + 7) ^ 2 := pow_le_pow_left₀ hK0 hKr 2
      have hC' : C ≤ 6 * (r + 7) + (r + 7) ^ 2 * r := by
        have : K ^ 2 * r ≤ (r + 7) ^ 2 * r := mul_le_mul_of_nonneg_right hK2 (by linarith)
        linarith
      have h1 : r ^ 5 ≤ U * (r - 8 * a - 1) := by
        have : U * 1 ≤ U * (r - 8 * a - 1) := mul_le_mul_of_nonneg_left (by linarith) hU0.le
        linarith
      have h2 : C * (r - 1) ≤ (6 * (r + 7) + (r + 7) ^ 2 * r) * r :=
        mul_le_mul hC' (by linarith) (by linarith) (by positivity)
      have hQ := polyQ r hr42
      have e : (6 * (r + 7) + (r + 7) ^ 2 * r) * r = r ^ 4 + 14 * r ^ 3 + 55 * r ^ 2 + 42 * r := by ring
      linarith

/-- Case A with exponent `1` at `s`: `F(s) = 2s + 1`, and the exponent-`1` identity has no solution. -/
theorem caseA_b1 (r s a b A B w1 w2 x y K : ℕ) (hr : r.Prime) (hs : s.Prime) (hb1 : b = 1) (ha4 : 4 ≤ a)
    (hKZ : (K : ℤ) = 4 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 1) (hrK : K < 2 * r) (hxy : x * y = K)
    (hxK : x ≤ K) (hw1K : w1 ≤ K) (hw2K : w2 ≤ K) (hro : Odd r)
    (eX : 2 * (A : ℤ) + w1 = x * (s : ℤ) ^ b) (eY : 2 * (B : ℤ) + w2 * r = y * (r : ℤ) ^ a)
    (hAc : ((r : ℤ) - 1) ^ 2 * A = ((a : ℤ) + 1) * r ^ 2 * (r : ℤ) ^ a - ((a : ℤ) + 2) * r * (r : ℤ) ^ a + 1)
    (hBc : ((s : ℤ) - 1) ^ 2 * B = ((b : ℤ) + 1) * s ^ 2 * (s : ℤ) ^ b - ((b : ℤ) + 2) * s * (s : ℤ) ^ b + 1) :
    False := by
  subst hb1
  have hBZ : (B : ℤ) = 2 * s + 1 := by
    have h1 := hBc
    push_cast at h1
    have h2 : ((s : ℤ) - 1) ^ 2 * ((B : ℤ) - (2 * s + 1)) = 0 := by linear_combination h1
    have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast hs.two_le
    have hs1 : ((s : ℤ) - 1) ^ 2 ≠ 0 := (pow_pos (by linarith) 2).ne'
    have := (mul_eq_zero.mp h2).resolve_left hs1
    linarith
  have eX1 : 2 * (A : ℤ) + w1 = x * (s : ℤ) := by rw [pow_one] at eX; exact eX
  have hK8 : (K : ℤ) = 8 * (a : ℤ) + 9 := by rw [hKZ]; push_cast; ring
  have hxyZ : (x : ℤ) * y = K := by exact_mod_cast hxy
  have hid := exp1_id (r : ℤ) (s : ℤ) (a : ℤ) ((r : ℤ) ^ a) (A : ℤ) (B : ℤ) (w1 : ℤ) (w2 : ℤ) (x : ℤ)
    (y : ℤ) (K : ℤ) hK8 hxyZ eX1 eY hBZ hAc
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr.one_lt.le
  have hro' : (r : ℤ) % 2 = 1 := by have := Nat.odd_iff.mp hro; omega
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hxw : (x : ℤ) * w2 ≤ K * K :=
    mul_le_mul (by exact_mod_cast hxK) (by exact_mod_cast hw2K) (by positivity) hK0
  have hC1 : (x : ℤ) * w2 * r ≤ K * K * r := mul_le_mul_of_nonneg_right hxw hr0
  have hw1Z : (w1 : ℤ) ≤ K := by exact_mod_cast hw1K
  have hxZ : (x : ℤ) ≤ K := by exact_mod_cast hxK
  have hC : 4 * (w1 : ℤ) + 2 * x + x * w2 * r ≤ 6 * K + K ^ 2 * r := by
    have e : (K : ℤ) ^ 2 * r = K * K * r := by ring
    linarith
  exact exp1_A (r : ℤ) (a : ℤ) ((r : ℤ) ^ a) (4 * w1 + 2 * x + x * w2 * r) (K : ℤ)
    (by exact_mod_cast ha4) hK8 (by exact_mod_cast hrK)
    (pow_le_pow_right₀ hr1 (by exact_mod_cast ha4))
    (fun h => pow_le_pow_right₀ hr1 (by exact_mod_cast h)) hro'
    (fun _ h' => by
      have h1 : r = 33 := by exact_mod_cast h'
      rw [h1] at hr; norm_num at hr)
    (by positivity) hC hid

/-- The pair system in the family: `F(r^a) = P w₁`, `F(s^b) = r B'` with `B' = Q w₂`, `w₁ w₂ ∣ K`,
`(2 F(r^a) + w₁)(2 B' + w₂) = K r^(a-1) s^b`, `r ≤ 4K`, `s > 4K² + 2` (and `s > 4K³` when `b = 4`): no solution. -/
theorem pair_gcd (r s a b A B B' P Q w1 w2 K : ℕ) (hK : K = 4 * (a + 1) * (b + 1) + 1)
    (hr : r.Prime) (hs : s.Prime) (ha : 1 ≤ a) (hb : b = 1 ∨ 4 ≤ b) (ha4 : b = 1 → 4 ≤ a)
    (hw : w1 * w2 ∣ K) (hrK : K < 2 * r) (hr4 : r ≤ 4 * K) (hsbig : 4 * K ^ 2 + 2 < s)
    (hb4 : b = 4 → 4 * K ^ 3 < s)
    (hAm : ∃ M, A = r * M + 1) (hBm : ∃ M, B = s * M + 1)
    (hAc : ((r : ℤ) - 1) ^ 2 * A = ((a : ℤ) + 1) * r ^ 2 * (r : ℤ) ^ a - ((a : ℤ) + 2) * r * (r : ℤ) ^ a + 1)
    (hBc : ((s : ℤ) - 1) ^ 2 * B = ((b : ℤ) + 1) * s ^ 2 * (s : ℤ) ^ b - ((b : ℤ) + 2) * s * (s : ℤ) ^ b + 1)
    (hBr : B = r * B') (hBK : K < B') (hQ : Q.Prime)
    (hA1 : A = P * w1) (hB1 : B' = Q * w2)
    (heq : (2 * A + w1) * (2 * B' + w2) = K * r ^ (a - 1) * s ^ b) : False := by
  have hab : 10 ≤ (a + 1) * (b + 1) := by
    rcases hb with h | h
    · have := ha4 h; rw [h]; omega
    · nlinarith
  have hK41 : 41 ≤ K := by
    have e : 4 * (a + 1) * (b + 1) = 4 * ((a + 1) * (b + 1)) := by ring
    omega
  have hK0 : 0 < K := by omega
  have hKo : K % 2 = 1 := Nat.odd_iff.mp ⟨2 * (a + 1) * (b + 1), by rw [hK]; ring⟩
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
  obtain ⟨MA, hMA⟩ := hAm
  obtain ⟨MB, hMB⟩ := hBm
  have hu0 : 0 < r ^ (a - 1) := pow_pos hr.pos _
  have hv0 : 0 < s ^ b := pow_pos hs.pos b
  have hro : Odd r := hr.odd_of_ne_two (by omega)
  have hra : r ^ a = r * r ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- `s ∤ Y`: `r Y = 2 F(s^b) + w₂ r ≡ 2 + w₂ r (mod s)` and `0 < 2 + w₂ r ≤ 4K² + 2 < s`
  have hsY : ¬ s ∣ 2 * B' + w2 := by
    intro h
    have h1 : s ∣ 2 * B + w2 * r := by
      have e : 2 * B + w2 * r = r * (2 * B' + w2) := by rw [hBr]; ring
      rw [e]; exact Dvd.dvd.mul_left h r
    have h2 : s ∣ w2 * r + 2 := dvd_two_add s B (w2 * r) MB hMB h1
    have h3 : s ≤ w2 * r + 2 := Nat.le_of_dvd (by omega) h2
    have h4 : w2 * r ≤ K * (4 * K) := Nat.mul_le_mul hw2K hr4
    have e2 : K * (4 * K) = 4 * K ^ 2 := by ring
    omega
  by_cases hrX : r ∣ 2 * A + w1
  · -- Case B: `w₁ = K`, `r = K + 2`, `w₂ = 1`; then `Y = 2 Q + 1` divides `r^(a-1)`, a power `r^j`
    have h2 : r ∣ 2 + w1 := by
      have := dvd_two_add r A w1 MA hMA hrX
      rwa [Nat.add_comm] at this
    obtain ⟨hw1e, hre⟩ := forced r w1 K hKo (by omega) hw1d hrK hw1K h2
    have hw2e : w2 = 1 := by
      have h : w1 * w2 ∣ w1 * 1 := Dvd.dvd.trans hw ⟨1, by rw [hw1e]⟩
      exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hw1 h)
    subst hw2e
    rw [mul_one] at hB1
    have e1 : (2 * P + 1) * (2 * B' + 1) = r ^ (a - 1) * s ^ b := by
      have h : K * ((2 * P + 1) * (2 * B' + 1)) = K * (r ^ (a - 1) * s ^ b) := by
        have e : 2 * A + w1 = K * (2 * P + 1) := by rw [hA1, hw1e]; ring
        rw [e] at heq
        calc K * ((2 * P + 1) * (2 * B' + 1)) = K * (2 * P + 1) * (2 * B' + 1) := by ring
          _ = K * r ^ (a - 1) * s ^ b := heq
          _ = K * (r ^ (a - 1) * s ^ b) := by ring
      exact Nat.eq_of_mul_eq_mul_left hK0 h
    have hcop : Nat.Coprime (2 * B' + 1) (s ^ b) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsY))
    have hYr : 2 * B' + 1 ∣ r ^ (a - 1) := hcop.dvd_of_dvd_mul_right ⟨2 * P + 1, by rw [← e1]; ring⟩
    obtain ⟨j, hj, hjY⟩ := (Nat.dvd_prime_pow hr).mp hYr
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · rw [pow_zero] at hjY; omega
      · rw [pow_one] at hjY; omega
    · exact not_prime_of_pow r j Q (by omega) hro hj2 (by rw [← hjY, hB1]) hQ
  · -- Case A: `X = x s^b`, `Y = y r^(a-1)`, `x y = K`; the δ identity for `V = s^b`
    have hYr : r ^ (a - 1) ∣ 2 * B' + w2 := by
      have hcop : Nat.Coprime (r ^ (a - 1)) (2 * A + w1) :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrX)
      exact hcop.dvd_of_dvd_mul_left ⟨K * s ^ b, by rw [heq]; ring⟩
    have hXs : s ^ b ∣ 2 * A + w1 := by
      have hcop : Nat.Coprime (s ^ b) (2 * B' + w2) :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsY)
      exact hcop.dvd_of_dvd_mul_right ⟨K * r ^ (a - 1), by rw [heq]; ring⟩
    obtain ⟨y, hy⟩ := hYr
    obtain ⟨x, hx⟩ := hXs
    have hxy : x * y = K := by
      have h1 : (r ^ (a - 1) * s ^ b) * (x * y) = (r ^ (a - 1) * s ^ b) * K := by
        have e : (2 * A + w1) * (2 * B' + w2) = (r ^ (a - 1) * s ^ b) * (x * y) := by rw [hx, hy]; ring
        rw [← e, heq]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu0 hv0) h1
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · rw [h, zero_mul] at hxy; omega
      · exact h
    have hy0 : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · rw [h, mul_zero] at hxy; omega
      · exact h
    have hyK : y ≤ K := (Nat.le_mul_of_pos_left y hx0).trans hxy.le
    have haK : 4 * a + 2 ≤ K := by
      have : 4 * (a + 1) * 2 ≤ 4 * (a + 1) * (b + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have eY' : 2 * B + w2 * r = y * r ^ a := by
      calc 2 * B + w2 * r = r * (2 * B' + w2) := by rw [hBr]; ring
        _ = r * (r ^ (a - 1) * y) := by rw [hy]
        _ = y * r ^ a := by rw [hra]; ring
    have hKZ : (K : ℤ) = 4 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 1 := by rw [hK]; push_cast; ring
    have hxyZ : (x : ℤ) * y = K := by exact_mod_cast hxy
    have eX : 2 * (A : ℤ) + w1 = x * (s : ℤ) ^ b := by
      have : ((2 * A + w1 : ℕ) : ℤ) = ((s ^ b * x : ℕ) : ℤ) := by rw [hx]
      push_cast at this; linarith
    have eY : 2 * (B : ℤ) + w2 * r = y * (r : ℤ) ^ a := by exact_mod_cast eY'
    rcases hb with hb1 | hb4'
    · have hxK : x ≤ K := (Nat.le_mul_of_pos_right x hy0).trans hxy.le
      exact caseA_b1 r s a b A B w1 w2 x y K hr hs hb1 (ha4 hb1) hKZ hrK hxy hxK hw1K hw2K hro eX eY hAc hBc
    have hbound := caseA_V (r : ℤ) (s : ℤ) (a : ℤ) (b : ℤ) ((r : ℤ) ^ a) ((s : ℤ) ^ b) (A : ℤ) (B : ℤ)
      (w1 : ℤ) (w2 : ℤ) (x : ℤ) (y : ℤ) (K : ℤ)
      (by exact_mod_cast hr.two_le) (by exact_mod_cast hs.two_le) (by exact_mod_cast ha)
      (pow_pos (by exact_mod_cast hs.pos) _) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hw1K) (by exact_mod_cast hw2K) (by exact_mod_cast hyK) (by exact_mod_cast haK)
      (by exact_mod_cast hr4) (by exact_mod_cast (by omega : 3 ≤ K)) hKZ hxyZ eX eY hAc hBc
    exact final_gcd (s : ℤ) (K : ℤ) b (by exact_mod_cast (by omega : 5 < K)) hb4' (by exact_mod_cast hsbig)
      (fun h => by exact_mod_cast hb4 h) hbound

/-- The family in terms of `A = F(r^a)`, `B = F(s^b) = r B'`: no solution of
`A B (2p+1)(2q+1) = K r^a s^b p q` when `s ∤ A`, `r ∤ B'`, `r ≤ 4K`, `s > 4K² + 2`, `b ≥ 4` (and `s > 4K³`
when `b = 4`), all primes above `(K-1)/2`. -/
theorem core_gcd (r s a b A B B' p q K : ℕ) (hK : K = 4 * (a + 1) * (b + 1) + 1)
    (hr : r.Prime) (hs : s.Prime) (ha : 1 ≤ a) (hb : b = 1 ∨ 4 ≤ b) (ha4 : b = 1 → 4 ≤ a)
    (hrK : K < 2 * r) (hr4 : r ≤ 4 * K) (hsbig : 4 * K ^ 2 + 2 < s) (hb4 : b = 4 → 4 * K ^ 3 < s)
    (hAm : ∃ M, A = r * M + 1) (hBm : ∃ M, B = s * M + 1)
    (hAc : ((r : ℤ) - 1) ^ 2 * A = ((a : ℤ) + 1) * r ^ 2 * (r : ℤ) ^ a - ((a : ℤ) + 2) * r * (r : ℤ) ^ a + 1)
    (hBc : ((s : ℤ) - 1) ^ 2 * B = ((b : ℤ) + 1) * s ^ 2 * (s : ℤ) ^ b - ((b : ℤ) + 2) * s * (s : ℤ) ^ b + 1)
    (hAge : 2 * r + 1 ≤ A) (hBge : 2 * s + 1 ≤ B) (hsA : ¬ s ∣ A) (hBr : B = r * B') (hrB : ¬ r ∣ B')
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hKp : K < 2 * p) (hKq : K < 2 * q)
    (hE : A * B * (2 * p + 1) * (2 * q + 1) = K * (r ^ a * s ^ b) * p * q) : False := by
  have hab : 10 ≤ (a + 1) * (b + 1) := by
    rcases hb with h | h
    · have := ha4 h; rw [h]; omega
    · nlinarith
  have hK41 : 41 ≤ K := by
    have e : 4 * (a + 1) * (b + 1) = 4 * ((a + 1) * (b + 1)) := by ring
    omega
  have hK0 : 0 < K := by omega
  have hKo : Odd K := ⟨2 * (a + 1) * (b + 1), by rw [hK]; ring⟩
  have hr0 := hr.pos
  have hra : r ^ a = r * r ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hE' : A * B' * (2 * p + 1) * (2 * q + 1) = K * (r ^ (a - 1) * s ^ b) * p * q := by
    have h : r * (A * B' * (2 * p + 1) * (2 * q + 1)) = r * (K * (r ^ (a - 1) * s ^ b) * p * q) := by
      calc r * (A * B' * (2 * p + 1) * (2 * q + 1)) = A * B * (2 * p + 1) * (2 * q + 1) := by
            rw [hBr]; ring
        _ = K * (r ^ a * s ^ b) * p * q := hE
        _ = r * (K * (r ^ (a - 1) * s ^ b) * p * q) := by rw [hra]; ring
    exact Nat.eq_of_mul_eq_mul_left hr0 h
  obtain ⟨MA, hMA⟩ := hAm
  obtain ⟨MB, hMB⟩ := hBm
  have hrA : ¬ r ∣ A := by
    intro h
    rw [hMA] at h
    have h1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_right r MA)).mp h
    exact hr.one_lt.ne' (Nat.dvd_one.mp h1)
  have hsB : ¬ s ∣ B' := by
    intro h
    have h0 : s ∣ B := by rw [hBr]; exact Dvd.dvd.mul_left h r
    rw [hMB] at h0
    have h1 : s ∣ 1 := (Nat.dvd_add_right (dvd_mul_right s MB)).mp h0
    exact hs.one_lt.ne' (Nat.dvd_one.mp h1)
  have cr : ∀ Z : ℕ, ¬ r ∣ Z → Nat.Coprime Z (r ^ (a - 1)) := fun Z hZ =>
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr hZ))
  have cs : ∀ Z : ℕ, ¬ s ∣ Z → Nat.Coprime Z (s ^ b) := fun Z hZ =>
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hs).mpr hZ))
  have hcopr : Nat.Coprime (A * B') (r ^ (a - 1) * s ^ b) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right (cr A hrA) (cs A hsA))
      (Nat.Coprime.mul_right (cr B' hrB) (cs B' hsB))
  have hdvd : A * B' ∣ K * (p * q) := by
    have h1 : A * B' ∣ (K * (p * q)) * (r ^ (a - 1) * s ^ b) := by
      refine ⟨(2 * p + 1) * (2 * q + 1), ?_⟩
      rw [show (K * (p * q)) * (r ^ (a - 1) * s ^ b) = K * (r ^ (a - 1) * s ^ b) * p * q by ring, ← hE']
      ring
    exact hcopr.dvd_of_dvd_mul_right h1
  have hsK : K < s := by nlinarith
  have hAK : K < A := by omega
  have hBK : K < B' := by
    by_contra h
    push Not at h
    have h1 : B ≤ 4 * K * K := by rw [hBr]; exact Nat.mul_le_mul hr4 h
    have e : 4 * K * K = 4 * K ^ 2 := by ring
    omega
  have lab : ∀ Z : ℕ, K < Z → Z ∣ K * (p * q) → p ∣ Z ∨ q ∣ Z := by
    intro Z hZ hZd
    by_contra hcon
    push Not at hcon
    have hcp : Z.Coprime p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hcon.1)
    have hcq : Z.Coprime q := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hcon.2)
    have hZK : Z ∣ K := (Nat.Coprime.mul_right hcp hcq).dvd_of_dvd_mul_right hZd
    exact absurd (Nat.le_of_dvd (by omega) hZK) (by omega)
  have dA : A ∣ K * (p * q) := (Dvd.intro B' rfl).trans hdvd
  have dB : B' ∣ K * (p * q) := (Dvd.intro_left A rfl).trans hdvd
  have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have finish : ∀ (P Q w1 w2 : ℕ), P.Prime → Q.Prime → 0 < P * Q → A = P * w1 → B' = Q * w2 →
      A * B' * (2 * P + 1) * (2 * Q + 1) = K * (r ^ (a - 1) * s ^ b) * P * Q → A * B' ∣ K * (P * Q) →
      False := by
    intro P Q w1 w2 hP hQ hPQ hA1 hB1 hE2 hd'
    have hw : w1 * w2 ∣ K := by
      have : (P * Q) * (w1 * w2) ∣ (P * Q) * K := by
        have e1 : A * B' = (P * Q) * (w1 * w2) := by rw [hA1, hB1]; ring
        have e2 : K * (P * Q) = (P * Q) * K := by ring
        rw [← e1, ← e2]; exact hd'
      exact Nat.dvd_of_mul_dvd_mul_left hPQ this
    have heq' : (2 * A + w1) * (2 * B' + w2) = K * r ^ (a - 1) * s ^ b := by
      have h1 : (P * Q) * ((2 * A + w1) * (2 * B' + w2)) = (P * Q) * (K * r ^ (a - 1) * s ^ b) := by
        have e : (P * Q) * ((2 * A + w1) * (2 * B' + w2)) = A * B' * (2 * P + 1) * (2 * Q + 1) := by
          rw [hA1, hB1]; ring
        rw [e, hE2]; ring
      exact Nat.eq_of_mul_eq_mul_left hPQ h1
    exact pair_gcd r s a b A B B' P Q w1 w2 K hK hr hs ha hb ha4 hw hrK hr4 hsbig hb4 ⟨MA, hMA⟩ ⟨MB, hMB⟩
      hAc hBc hBr hBK hQ hA1 hB1 heq'
  rcases lab A hAK dA with hpA | hqA <;> rcases lab B' hBK dB with hpB | hqB
  · exact two_same K p q A B' hp hq hpq hKo hKp hAK hBK hpA hpB hdvd
  · obtain ⟨w1, hw1⟩ := hpA
    obtain ⟨w2, hw2⟩ := hqB
    exact finish p q w1 w2 hp hq hpq0 hw1 hw2 hE' hdvd
  · obtain ⟨w1, hw1⟩ := hqA
    obtain ⟨w2, hw2⟩ := hpB
    refine finish q p w1 w2 hq hp (by rw [mul_comm]; exact hpq0) hw1 hw2
      (by rw [show K * (r ^ (a - 1) * s ^ b) * q * p = K * (r ^ (a - 1) * s ^ b) * p * q by ring, ← hE']; ring) ?_
    rw [mul_comm q p]; exact hdvd
  · exact two_same K q p A B' hq hp hpq.symm hKo hKq hAK hBK hqA hqB (by rw [mul_comm q p]; exact hdvd)

/-- The family at the level of `m`: two primes `r ≠ s` of `m`, `s > 4K² + 2` (and `s > 4K³` when its exponent
is `4`), `s ∤ F(r^a)`, `r ∥ F(s^b)`, some prime of `m` at most `4K`, `m` not squarefree. -/
theorem no_family_gcd (m p q : ℕ)
    (hcard : m.primeFactors.card = 2)
    (hrm : ∀ r ∈ m.primeFactors, 2 * m.divisors.card < r)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hτp : 2 * m.divisors.card < p) (hτq : 2 * m.divisors.card < q)
    (hmod : ∀ r ∈ m.primeFactors, m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)
    (hsm : ¬ (∀ r ∈ m.primeFactors, 4 * (4 * m.divisors.card + 1) < r))
    (r s : ℕ) (hrmem : r ∈ m.primeFactors) (hsmem : s ∈ m.primeFactors) (hrs : r ≠ s)
    (hsq : ¬ Squarefree m) (hsbig : 4 * (4 * m.divisors.card + 1) ^ 2 + 2 < s)
    (hb4 : m.factorization s = 4 → 4 * (4 * m.divisors.card + 1) ^ 3 < s)
    (hk : ¬ s ∣ ∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card)
    (hl : r ∣ ∑ d ∈ (s ^ m.factorization s).divisors, d * d.divisors.card)
    (hl2 : ¬ r ^ 2 ∣ ∑ d ∈ (s ^ m.factorization s).divisors, d * d.divisors.card) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  intro hsol
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
  have hpf : m.primeFactors = {r, s} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hcard, Finset.card_pair hrs]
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
  have hmb : m.factorization s % 4 = 0 ∨ m.factorization s % 4 = 1 := hmod s hsmem
  have hr4' : r ≤ 4 * (4 * m.divisors.card + 1) := by
    push Not at hsm
    obtain ⟨t, ht, htle⟩ := hsm
    rw [hpf] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact htle
    · exfalso
      have : 4 * (4 * m.divisors.card + 1) ≤ 4 * (4 * m.divisors.card + 1) ^ 2 := by nlinarith
      omega
  have hrm' := hrm r hrmem
  set a := m.factorization r with hadef
  set b := m.factorization s with hbdef
  have hbpos : 0 < b := hs.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hsmem)
  have hb4' : b = 1 ∨ 4 ≤ b := by omega
  have hma : a % 4 = 0 ∨ a % 4 = 1 := hmod r hrmem
  have ha4 : b = 1 → 4 ≤ a := by
    intro hb1
    by_contra hlt
    have ha1 : a = 1 := by omega
    apply hsq
    rw [hmrs, ha1, hb1, pow_one, pow_one]
    exact Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hr hs).mpr hrs, hr.prime.squarefree,
      hs.prime.squarefree⟩
  set A := ∑ d ∈ (r ^ a).divisors, d * d.divisors.card with hAdef
  set B := ∑ d ∈ (s ^ b).divisors, d * d.divisors.card with hBdef
  set K := 4 * (a + 1) * (b + 1) + 1 with hKdef
  have hKτ : 4 * m.divisors.card + 1 = K := by rw [hτ, hKdef]; ring
  rw [hKτ] at hsbig hb4 hr4'
  rw [hKτ, hFm] at hsol
  have hτ2 : 2 * m.divisors.card = 2 * (a + 1) * (b + 1) := by rw [hτ]; ring
  have hKp : K < 2 * p := by omega
  have hKq : K < 2 * q := by omega
  have hrK : K < 2 * r := by omega
  have hAr : ∃ M, A = r * M + 1 := by rw [hAdef, full_prime_pow hr]; exact sum_mod_r r a
  have hBs : ∃ M, B = s * M + 1 := by rw [hBdef, full_prime_pow hs]; exact sum_mod_r s b
  have hAge : 2 * r + 1 ≤ A := F_pow_ge r a hr ha
  have hBge : 2 * s + 1 ≤ B := F_pow_ge s b hs (by omega)
  have hAc : ((r : ℤ) - 1) ^ 2 * (A : ℤ) =
      ((a : ℤ) + 1) * r ^ 2 * (r : ℤ) ^ a - ((a : ℤ) + 2) * r * (r : ℤ) ^ a + 1 := by
    rw [hAdef, full_prime_pow hr]; exact sum_closed r a
  have hBc : ((s : ℤ) - 1) ^ 2 * (B : ℤ) =
      ((b : ℤ) + 1) * s ^ 2 * (s : ℤ) ^ b - ((b : ℤ) + 2) * s * (s : ℤ) ^ b + 1 := by
    rw [hBdef, full_prime_pow hs]; exact sum_closed s b
  have hE : A * B * (2 * p + 1) * (2 * q + 1) = K * (r ^ a * s ^ b) * p * q := by
    rw [hsol, ← hmrs]
  obtain ⟨B', hBr⟩ := hl
  have hrB : ¬ r ∣ B' := by
    rintro ⟨c, rfl⟩
    exact hl2 ⟨c, by rw [hBr]; ring⟩
  exact core_gcd r s a b A B B' p q K hKdef hr hs ha hb4' ha4 hrK hr4' hsbig hb4 hAr hBs hAc hBc hAge hBge hk
    hBr hrB hp hq hpq hKp hKq hE

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2 with every prime of `m` at most `4K² + 2`. -/
def H1 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∃ r ∈ m.primeFactors, r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → m.primeFactors.card = 2 →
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
  (∀ r ∈ m.primeFactors, r ≤ 4 * K ^ 2 + 2) →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2 with a prime `s` of `m` above `4K² + 2`, outside
the big-prime family (`b = 4` with `s ≤ 4K³`, or `s ∣ F(r^a)`, or `r ∤ F(s^b)`, or `r² ∣ F(s^b)`). -/
def H2 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∃ r ∈ m.primeFactors, r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → m.primeFactors.card = 2 →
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
  (∃ s ∈ m.primeFactors, 4 * K ^ 2 + 2 < s) →
  (∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, r ≠ s → 4 * K ^ 2 + 2 < s →
    (m.factorization s = 4 → 4 * K ^ 3 < s) → ¬ s ∣ F (r ^ m.factorization r) →
    r ∣ F (s ^ m.factorization s) → r ^ 2 ∣ F (s ^ m.factorization s)) →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m p q K F h4 h8 h7 hsp hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hsm hft
  by_cases hfam : ∃ r ∈ m.primeFactors, ∃ s ∈ m.primeFactors, r ≠ s ∧ 4 * K ^ 2 + 2 < s ∧
      (m.factorization s = 4 → 4 * K ^ 3 < s) ∧ ¬ s ∣ F (r ^ m.factorization r) ∧
      r ∣ F (s ^ m.factorization s) ∧ ¬ r ^ 2 ∣ F (s ^ m.factorization s)
  · obtain ⟨r, hr, s, hs, hrs, hb, hb4, hk, hl, hl2⟩ := hfam
    exact no_family_gcd m p q hcard (fun r hr => (hrm r hr).1) hp hq hpq hτp hτq (fun r hr => (hrm r hr).2)
      hsm r s hr hs hrs hsq hb hb4 hk hl hl2
  by_cases hB : ∀ r ∈ m.primeFactors, r ≤ 4 * K ^ 2 + 2
  · exact h1 m p q h4 h8 h7 hsp hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hsm hft hB
  push Not at hB
  refine h2 m p q h4 h8 h7 hsp hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hsm hft hB ?_
  intro r hr s hs hrs hb hb4 hk hl
  by_contra hl2
  exact hfam ⟨r, hr, s, hs, hrs, hb, hb4, hk, hl, hl2⟩

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
