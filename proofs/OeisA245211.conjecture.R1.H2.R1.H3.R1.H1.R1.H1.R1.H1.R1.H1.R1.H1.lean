import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1: `m = r^a s^b` with two distinct primes, `gcd(m, F m) = 1`, every exponent at least `2` (so at
least `4`, being `≡ 0, 1 (mod 4)`), `K = 4 τ(m) + 1` not prime (both primes of `m` at most `4K`; not used): no fixed point.

Proof (`n = m p q`, `F m (2p+1)(2q+1) = K m p q`). From `gcd(m, F m) = 1`: `F(r^a) = P w₁`, `F(s^b) = Q w₂`,
`{P, Q} = {p, q}`, `w₁ w₂ ∣ K` and `X Y = K r^a s^b` for `X = 2 F(r^a) + w₁`, `Y = 2 F(s^b) + w₂`.
* `r ∣ X` forces `w₁ = K`, `r = K + 2`, `w₂ = 1`; then `Y = 2Q + 1` divides `r^a`, so `Y = r^j` with `j ≥ 2`
  and `Q` is composite. `s ∣ Y` is symmetric.
* Otherwise `X = x V`, `Y = y U` (`U = r^a`, `V = s^b`, `x y = K`): `x V = 2(a+1) U + c₁`, `y U = 2(b+1) V + c₂`
  with `c₁ = 2F(r^(a-1)) + w₁`, a linear system of determinant `-1`. Since `(r-1)² c₁ = 2(a(r-1)-1) U + 2 + w₁(r-1)²`
  (and the same for `c₂`), solving it gives `U δ = M_U`, `V δ = M_V` for an integer `δ` and positive `M_U`, `M_V`
  at most `2K(K+2) r² s²`. So `δ ≥ 1` and `r^a s^b ≤ (2K(K+2))² r⁴ s⁴`, false for `a + b ≥ 13` because both primes
  exceed `K/2` and `K ≥ 201`.
* `a + b ≤ 12`: `(4,4)`, `(4,8)`, `(8,4)` give `K = 101, 181` prime; `(4,5)`, `(5,4)`, `(5,5)` give `τ ≡ 0 (mod 3)`
  and an exponent `≡ 5 (mod 6)`, excluded by the mod-`3` premise.
-/

namespace A245211Delta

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

/-- `M_U ≤ 2K(K+2) r² s²`. -/
theorem M_bound (R S r s b w1 w2 x K : ℤ) (hR1 : 1 ≤ R) (hRr : R ≤ r) (hS1 : 1 ≤ S) (hSs : S ≤ s)
    (hb : 1 ≤ b) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hx : 0 ≤ x)
    (hw1K : w1 ≤ K) (hw2K : w2 ≤ K) (hxK : x ≤ K) (hbK : 4 * b + 2 ≤ K) :
    2 * (b + 1) * (2 + w1 * R ^ 2) * S ^ 2 + x * R ^ 2 * (2 + w2 * S ^ 2)
        + 2 * (b * S - 1) * (2 + w1 * R ^ 2) ≤ 2 * K * (K + 2) * (r ^ 2 * s ^ 2) := by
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
  have t4 : (w1 + 2) * (4 * b + 2) + x * (w2 + 2) ≤ 2 * K * (K + 2) := by
    have u1 : (w1 + 2) * (4 * b + 2) ≤ (K + 2) * K :=
      mul_le_mul (by linarith) hbK (by linarith) (by linarith)
    have u2 : x * (w2 + 2) ≤ K * (K + 2) := mul_le_mul hxK (by linarith) (by linarith) (by linarith)
    nlinarith
  calc 2 * (b + 1) * (2 + w1 * R ^ 2) * S ^ 2 + x * R ^ 2 * (2 + w2 * S ^ 2)
        + 2 * (b * S - 1) * (2 + w1 * R ^ 2)
      ≤ 2 * (b + 1) * ((w1 + 2) * r ^ 2) * s ^ 2 + x * r ^ 2 * ((w2 + 2) * s ^ 2)
        + 2 * (b * s ^ 2) * ((w1 + 2) * r ^ 2) := by linarith
    _ = ((w1 + 2) * (4 * b + 2) + x * (w2 + 2)) * (r ^ 2 * s ^ 2) := by ring
    _ ≤ 2 * K * (K + 2) * (r ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_right t4 (mul_nonneg (sq_nonneg r) (sq_nonneg s))

/-- Case A in `ℤ`: `U V ≤ (2K(K+2))² r⁴ s⁴`. -/
theorem caseA_bound (r s a b U V A B w1 w2 x y K : ℤ) (hr : 2 ≤ r) (hs : 2 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hU : 0 < U) (hV : 0 < V) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw1K : w1 ≤ K) (hw2K : w2 ≤ K) (hxK : x ≤ K) (hyK : y ≤ K) (haK : 4 * a + 2 ≤ K)
    (hbK : 4 * b + 2 ≤ K)
    (hK : K = 4 * (a + 1) * (b + 1) + 1) (hxy : x * y = K)
    (eX : 2 * A + w1 = x * V) (eY : 2 * B + w2 = y * U)
    (hAc : (r - 1) ^ 2 * A = (a + 1) * r ^ 2 * U - (a + 2) * r * U + 1)
    (hBc : (s - 1) ^ 2 * B = (b + 1) * s ^ 2 * V - (b + 2) * s * V + 1) :
    U * V ≤ (2 * K * (K + 2)) ^ 2 * (r ^ 4 * s ^ 4) := by
  have hdU := delta_U r s a b U V A B w1 w2 x y K hK hxy eX eY hAc hBc
  have hdV := delta_V r s a b U V A B w1 w2 x y K hK hxy eX eY hAc hBc
  generalize hδ : (r - 1) ^ 2 * (s - 1) ^ 2 - 4 * (b + 1) * (a * (r - 1) - 1) * (s - 1) ^ 2
        - 4 * (a + 1) * (b * (s - 1) - 1) * (r - 1) ^ 2 - 4 * (a * (r - 1) - 1) * (b * (s - 1) - 1) = δ
    at hdU hdV
  have hMU := M_pos (r - 1) (s - 1) b w1 w2 x (by linarith) (by linarith) hb hw1 hw2 hx
  have hMV := M_pos (s - 1) (r - 1) a w2 w1 y (by linarith) (by linarith) ha hw2 hw1 hy
  have hBU := M_bound (r - 1) (s - 1) r s b w1 w2 x K (by linarith) (by linarith) (by linarith) (by linarith)
    hb hw1 hw2 hx hw1K hw2K hxK hbK
  have hBV := M_bound (s - 1) (r - 1) s r a w2 w1 y K (by linarith) (by linarith) (by linarith) (by linarith)
    ha hw2 hw1 hy hw2K hw1K hyK haK
  generalize hMUd : 2 * (b + 1) * (2 + w1 * (r - 1) ^ 2) * (s - 1) ^ 2 + x * (r - 1) ^ 2 * (2 + w2 * (s - 1) ^ 2)
        + 2 * (b * (s - 1) - 1) * (2 + w1 * (r - 1) ^ 2) = MU at hdU hMU hBU
  generalize hMVd : 2 * (a + 1) * (2 + w2 * (s - 1) ^ 2) * (r - 1) ^ 2 + y * (s - 1) ^ 2 * (2 + w1 * (r - 1) ^ 2)
        + 2 * (a * (r - 1) - 1) * (2 + w2 * (s - 1) ^ 2) = MV at hdV hMV hBV
  have hδ1 : 1 ≤ δ := by
    by_contra h
    push Not at h
    have : U * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hU.le (by linarith)
    linarith
  have hUM : U ≤ MU := by
    have : U * 1 ≤ U * δ := mul_le_mul_of_nonneg_left hδ1 hU.le
    linarith
  have hVM : V ≤ MV := by
    have : V * 1 ≤ V * δ := mul_le_mul_of_nonneg_left hδ1 hV.le
    linarith
  have hprod : U * V ≤ MU * MV := mul_le_mul hUM hVM hV.le hMU.le
  have hK0 : 0 ≤ 2 * K * (K + 2) * (r ^ 2 * s ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
      (mul_nonneg (sq_nonneg r) (sq_nonneg s))
  have h2 : MU * MV ≤ (2 * K * (K + 2) * (r ^ 2 * s ^ 2)) * (2 * K * (K + 2) * (s ^ 2 * r ^ 2)) :=
    mul_le_mul hBU hBV hMV.le hK0
  calc U * V ≤ MU * MV := hprod
    _ ≤ (2 * K * (K + 2) * (r ^ 2 * s ^ 2)) * (2 * K * (K + 2) * (s ^ 2 * r ^ 2)) := h2
    _ = (2 * K * (K + 2)) ^ 2 * (r ^ 4 * s ^ 4) := by ring

/-- Large exponents: with `a = 4 + i`, `b = 4 + j`, `i + j ≥ 5`, primes above `K / 2` and `K ≥ 201`,
`r^a s^b > (2K(K+2))² r⁴ s⁴`. -/
theorem final_ineq (r s K : ℤ) (i j : ℕ) (hK : 201 ≤ K) (hr : K < 2 * r) (hs : K < 2 * s) (hij : 5 ≤ i + j)
    (h : r ^ (4 + i) * s ^ (4 + j) ≤ (2 * K * (K + 2)) ^ 2 * (r ^ 4 * s ^ 4)) : False := by
  obtain ⟨m, hmr, hms, hm⟩ : ∃ m : ℤ, m ≤ r ∧ m ≤ s ∧ K < 2 * m := by
    rcases le_total r s with h' | h'
    · exact ⟨r, le_rfl, h', hr⟩
    · exact ⟨s, h', le_rfl, hs⟩
  have hm1 : 1 ≤ m := by linarith
  have h1 : m ^ i ≤ r ^ i := pow_le_pow_left₀ (by linarith) hmr i
  have h2 : m ^ j ≤ s ^ j := pow_le_pow_left₀ (by linarith) hms j
  have h3 : m ^ 5 ≤ m ^ (i + j) := pow_le_pow_right₀ hm1 hij
  have h4 : m ^ 5 ≤ r ^ i * s ^ j := by
    rw [pow_add] at h3
    calc m ^ 5 ≤ m ^ i * m ^ j := h3
      _ ≤ r ^ i * s ^ j := mul_le_mul h1 h2 (pow_nonneg (by linarith) j) (pow_nonneg (by linarith) i)
  have hp : 128 * (K ^ 2 * (K + 2) ^ 2) < (K + 1) ^ 5 := by
    obtain ⟨t, rfl⟩ : ∃ t, K = 201 + t := ⟨K - 201, by ring⟩
    have ht : 0 ≤ t := by linarith
    have e : (201 + t + 1) ^ 5 - 128 * ((201 + t) ^ 2 * (201 + t + 2) ^ 2) =
        123217960480 + 4104822608 * t + 51086864 * t ^ 2 + 304616 * t ^ 3 + 882 * t ^ 4 + t ^ 5 := by ring
    have p2 := pow_nonneg ht 2
    have p3 := pow_nonneg ht 3
    have p4 := pow_nonneg ht 4
    have p5 := pow_nonneg ht 5
    nlinarith
  have h5 : (K + 1) ^ 5 ≤ (2 * m) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have h6 : (2 * K * (K + 2)) ^ 2 < m ^ 5 := by
    have e1 : (2 * m) ^ 5 = 32 * m ^ 5 := by ring
    have e2 : (2 * K * (K + 2)) ^ 2 = 4 * (K ^ 2 * (K + 2) ^ 2) := by ring
    rw [e1] at h5
    rw [e2]
    linarith
  have hrs : 0 < r ^ 4 * s ^ 4 := mul_pos (pow_pos (by linarith) 4) (pow_pos (by linarith) 4)
  have e : r ^ (4 + i) * s ^ (4 + j) = (r ^ 4 * s ^ 4) * (r ^ i * s ^ j) := by ring
  rw [e] at h
  have : (r ^ 4 * s ^ 4) * (2 * K * (K + 2)) ^ 2 < (r ^ 4 * s ^ 4) * (r ^ i * s ^ j) :=
    mul_lt_mul_of_pos_left (lt_of_lt_of_le h6 h4) hrs
  linarith

/-- The pair system `(2A + w₁)(2B + w₂) = K r^a s^b` (`A = F(r^a) = P w₁`, `B = F(s^b) = Q w₂`, `w₁ w₂ ∣ K`,
`P`, `Q` prime, primes `r ≠ s` above `(K-1)/2`) has no solution for `a, b ≥ 4`, `a + b ≥ 13`. -/
theorem pair_big (r s a b A B P Q w1 w2 K : ℕ) (hK : K = 4 * (a + 1) * (b + 1) + 1)
    (hr : r.Prime) (hs : s.Prime) (ha : 4 ≤ a) (hb : 4 ≤ b) (hab : 13 ≤ a + b)
    (hw : w1 * w2 ∣ K) (hrK : K < 2 * r) (hsK : K < 2 * s)
    (hAm : ∃ M, A = r * M + 1) (hBm : ∃ M, B = s * M + 1)
    (hAc : ((r : ℤ) - 1) ^ 2 * A = ((a : ℤ) + 1) * r ^ 2 * (r : ℤ) ^ a - ((a : ℤ) + 2) * r * (r : ℤ) ^ a + 1)
    (hBc : ((s : ℤ) - 1) ^ 2 * B = ((b : ℤ) + 1) * s ^ 2 * (s : ℤ) ^ b - ((b : ℤ) + 2) * s * (s : ℤ) ^ b + 1)
    (hAge : 2 * r + 1 ≤ A) (hBge : 2 * s + 1 ≤ B) (hP : P.Prime) (hQ : Q.Prime)
    (hA1 : A = P * w1) (hB1 : B = Q * w2)
    (heq : (2 * A + w1) * (2 * B + w2) = K * r ^ a * s ^ b) : False := by
  obtain ⟨i, ha'⟩ : ∃ i, a = 4 + i := ⟨a - 4, by omega⟩
  obtain ⟨j, hb'⟩ : ∃ j, b = 4 + j := ⟨b - 4, by omega⟩
  have hKe : K = 2 * (50 + 10 * i + 10 * j + 2 * (i * j)) + 1 := by rw [hK, ha', hb']; ring
  have hK201 : 201 ≤ K := by omega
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
  obtain ⟨MA, hMA⟩ := hAm
  obtain ⟨MB, hMB⟩ := hBm
  have hu0 : 0 < r ^ a := pow_pos hr.pos a
  have hv0 : 0 < s ^ b := pow_pos hs.pos b
  have hro : Odd r := hr.odd_of_ne_two (by omega)
  have hso : Odd s := hs.odd_of_ne_two (by omega)
  by_cases hrX : r ∣ 2 * A + w1
  · -- Case B: `w₁ = K`, `r = K + 2`, `w₂ = 1`; then `Y = 2 Q + 1` is a power `r^j`, `j ≥ 2`
    have h2 : r ∣ 2 + w1 := by
      have := dvd_two_add r A w1 MA hMA hrX
      rwa [Nat.add_comm] at this
    obtain ⟨hw1e, hre⟩ := forced r w1 K hKo (by omega) hw1d hrK hw1K h2
    have hw2e : w2 = 1 := by
      have h : w1 * w2 ∣ w1 * 1 := Dvd.dvd.trans hw ⟨1, by rw [hw1e]⟩
      exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hw1 h)
    subst hw2e
    rw [mul_one] at hB1
    have hsY : ¬ s ∣ 2 * B + 1 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) (dvd_two_add s B 1 MB hMB h)
      omega
    have e1 : (2 * P + 1) * (2 * B + 1) = r ^ a * s ^ b := by
      have h : K * ((2 * P + 1) * (2 * B + 1)) = K * (r ^ a * s ^ b) := by
        have e : 2 * A + w1 = K * (2 * P + 1) := by rw [hA1, hw1e]; ring
        rw [e] at heq
        calc K * ((2 * P + 1) * (2 * B + 1)) = K * (2 * P + 1) * (2 * B + 1) := by ring
          _ = K * r ^ a * s ^ b := heq
          _ = K * (r ^ a * s ^ b) := by ring
      exact Nat.eq_of_mul_eq_mul_left hK0 h
    have hcop : Nat.Coprime (2 * B + 1) (s ^ b) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsY))
    have hYr : 2 * B + 1 ∣ r ^ a := hcop.dvd_of_dvd_mul_right ⟨2 * P + 1, by rw [← e1]; ring⟩
    obtain ⟨j, hj, hjY⟩ := (Nat.dvd_prime_pow hr).mp hYr
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · rw [pow_zero] at hjY; omega
      · rw [pow_one] at hjY; omega
    · exact not_prime_of_pow r j Q (by omega) hro hj2 (by rw [← hjY, hB1]) hQ
  by_cases hsY : s ∣ 2 * B + w2
  · -- Case B': `w₂ = K`, `s = K + 2`, `w₁ = 1`; then `X = 2 P + 1` is a power `s^j`, `j ≥ 2`
    have h2 : s ∣ 2 + w2 := by
      have := dvd_two_add s B w2 MB hMB hsY
      rwa [Nat.add_comm] at this
    obtain ⟨hw2e, hse⟩ := forced s w2 K hKo (by omega) hw2d hsK hw2K h2
    have hw1e : w1 = 1 := by
      have h : w1 * w2 ∣ 1 * w2 := Dvd.dvd.trans hw ⟨1, by rw [hw2e, one_mul, mul_one]⟩
      exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hw2 h)
    subst hw1e
    rw [mul_one] at hA1
    have e1 : (2 * A + 1) * (2 * Q + 1) = r ^ a * s ^ b := by
      have h : K * ((2 * A + 1) * (2 * Q + 1)) = K * (r ^ a * s ^ b) := by
        have e : 2 * B + w2 = K * (2 * Q + 1) := by rw [hB1, hw2e]; ring
        rw [e] at heq
        calc K * ((2 * A + 1) * (2 * Q + 1)) = (2 * A + 1) * (K * (2 * Q + 1)) := by ring
          _ = K * r ^ a * s ^ b := heq
          _ = K * (r ^ a * s ^ b) := by ring
      exact Nat.eq_of_mul_eq_mul_left hK0 h
    have hcop : Nat.Coprime (2 * A + 1) (r ^ a) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrX))
    have hXs : 2 * A + 1 ∣ s ^ b := hcop.dvd_of_dvd_mul_left ⟨2 * Q + 1, by rw [← e1]⟩
    obtain ⟨j, hj, hjX⟩ := (Nat.dvd_prime_pow hs).mp hXs
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · rw [pow_zero] at hjX; omega
      · rw [pow_one] at hjX; omega
    · exact not_prime_of_pow s j P (by omega) hso hj2 (by rw [← hjX, hA1]) hP
  · -- Case A: `X = x s^b`, `Y = y r^a`, `x y = K`; the δ argument
    have hYr : r ^ a ∣ 2 * B + w2 := by
      have hcop : Nat.Coprime (r ^ a) (2 * A + w1) :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrX)
      exact hcop.dvd_of_dvd_mul_left ⟨K * s ^ b, by rw [heq]; ring⟩
    have hXs : s ^ b ∣ 2 * A + w1 := by
      have hcop : Nat.Coprime (s ^ b) (2 * B + w2) :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsY)
      exact hcop.dvd_of_dvd_mul_right ⟨K * r ^ a, by rw [heq]; ring⟩
    obtain ⟨y, hy⟩ := hYr
    obtain ⟨x, hx⟩ := hXs
    have hxy : x * y = K := by
      have h1 : (r ^ a * s ^ b) * (x * y) = (r ^ a * s ^ b) * K := by
        have e : (2 * A + w1) * (2 * B + w2) = (r ^ a * s ^ b) * (x * y) := by rw [hx, hy]; ring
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
    have hxK : x ≤ K := (Nat.le_mul_of_pos_right x hy0).trans hxy.le
    have hyK : y ≤ K := (Nat.le_mul_of_pos_left y hx0).trans hxy.le
    have haK : 4 * a + 2 ≤ K := by omega
    have hbK : 4 * b + 2 ≤ K := by omega
    have hKZ : (K : ℤ) = 4 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 1 := by rw [hK]; push_cast; ring
    have hxyZ : (x : ℤ) * y = K := by exact_mod_cast hxy
    have eX : 2 * (A : ℤ) + w1 = x * (s : ℤ) ^ b := by
      have : ((2 * A + w1 : ℕ) : ℤ) = ((s ^ b * x : ℕ) : ℤ) := by rw [hx]
      push_cast at this; linarith
    have eY : 2 * (B : ℤ) + w2 = y * (r : ℤ) ^ a := by
      have : ((2 * B + w2 : ℕ) : ℤ) = ((r ^ a * y : ℕ) : ℤ) := by rw [hy]
      push_cast at this; linarith
    have hbound := caseA_bound (r : ℤ) (s : ℤ) (a : ℤ) (b : ℤ) ((r : ℤ) ^ a) ((s : ℤ) ^ b) (A : ℤ) (B : ℤ)
      (w1 : ℤ) (w2 : ℤ) (x : ℤ) (y : ℤ) (K : ℤ)
      (by exact_mod_cast hr.two_le) (by exact_mod_cast hs.two_le) (by exact_mod_cast (by omega : 1 ≤ a))
      (by exact_mod_cast (by omega : 1 ≤ b)) (pow_pos (by exact_mod_cast hr.pos) _)
      (pow_pos (by exact_mod_cast hs.pos) _) (by positivity) (by positivity)
      (by positivity) (by positivity) (by exact_mod_cast hw1K) (by exact_mod_cast hw2K)
      (by exact_mod_cast hxK) (by exact_mod_cast hyK) (by exact_mod_cast haK) (by exact_mod_cast hbK)
      hKZ hxyZ eX eY hAc hBc
    rw [ha', hb'] at hbound
    exact final_ineq (r : ℤ) (s : ℤ) (K : ℤ) i j (by exact_mod_cast hK201) (by exact_mod_cast hrK)
      (by exact_mod_cast hsK) (by omega) hbound

/-- `ω(m) = 2`, `gcd(m, F m) = 1`, every exponent `≥ 2` (so `≥ 4`, being `≡ 0, 1 (mod 4)`), `K` not prime,
the mod-`3` premise: no solution of `F m (2p+1)(2q+1) = K m p q`. -/
theorem no_solution_delta (m p q : ℕ)
    (hsp : ∀ r ∈ m.primeFactors, ¬ r ∣ (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card))
    (hcard : m.primeFactors.card = 2)
    (hrm : ∀ r ∈ m.primeFactors, 2 * m.divisors.card < r)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hτp : 2 * m.divisors.card < p) (hτq : 2 * m.divisors.card < q)
    (hmod : ∀ r ∈ m.primeFactors, m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)
    (h3 : m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
      ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧ (m.factorization r = 1 → r % 3 = 2))
    (hnot : ¬ (4 * m.divisors.card + 1).Prime)
    (hE2 : ∀ r ∈ m.primeFactors, 2 ≤ m.factorization r) :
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
  have ha2 := hE2 r hrmem
  have hb2 := hE2 s hsmem
  have hma : m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1 := hmod r hrmem
  have hmb : m.factorization s % 4 = 0 ∨ m.factorization s % 4 = 1 := hmod s hsmem
  have h3r : m.divisors.card % 3 ≠ 2 → m.factorization r % 6 ≠ 5 := fun h => ((h3 h).2.2 r hrmem).1
  have h3s : m.divisors.card % 3 ≠ 2 → m.factorization s % 6 ≠ 5 := fun h => ((h3 h).2.2 s hsmem).1
  set a := m.factorization r with hadef
  set b := m.factorization s with hbdef
  have ha4 : 4 ≤ a := by omega
  have hb4 : 4 ≤ b := by omega
  -- the six exponent pairs with `a + b ≤ 12`: `K` prime, or an exponent `5` with `τ ≡ 0 (mod 3)`
  have hab : 13 ≤ a + b := by
    by_contra hlt
    push Not at hlt
    have hcases : (a = 4 ∧ b = 4) ∨ (a = 4 ∧ b = 8) ∨ (a = 8 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨
        (a = 5 ∧ b = 5) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply hnot; rw [hτ, h1, h2]; norm_num
    · apply hnot; rw [hτ, h1, h2]; norm_num
    · apply hnot; rw [hτ, h1, h2]; norm_num
    · exact h3s (by rw [hτ, h1, h2]; norm_num) (by omega)
    · exact h3r (by rw [hτ, h1, h2]; norm_num) (by omega)
    · exact h3r (by rw [hτ, h1, h2]; norm_num) (by omega)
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
    exact pair_big r s a b A B P Q w1 w2 K hKdef hr hs ha4 hb4 hab hw hrK hsK hAr hBs hAc hBc hAge hBge
      hP hQ hA1 hB1 heq'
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

end A245211Delta

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m p q K F _ _ _ hsp _ hcard hrm hp hq _ _ hpq hτp hτq h3 _ _ _ _ hK hE _
  exact A245211Delta.no_solution_delta m p q hsp hcard (fun r hr => (hrm r hr).1) hp hq hpq hτp hτq
    (fun r hr => (hrm r hr).2) h3 hK hE
