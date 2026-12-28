import OMAReductions.R_mo_141744_R3

-- Step mo-141744.R3.H1: hypothesis H1 of reduction mo-141744.R3 (First Cuboid Conjecture)
-- Credit: @ebastos

namespace OMA.P_mo_141744_R3_H1

open Polynomial

private lemma no_sq_eq_prime_mul_sq {p : ℕ} (hp : p.Prime) {u v : ℕ}
    (h : u ^ 2 = p * v ^ 2) : v = 0 := by
  by_contra hv
  have hu : u ≠ 0 := by
    intro hu0
    rw [hu0] at h
    have : p * v ^ 2 ≠ 0 := mul_ne_zero hp.ne_zero (pow_ne_zero 2 hv)
    omega
  have hf := congrArg (fun n => n.factorization p) h
  rw [Nat.factorization_pow, Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hv),
    Nat.factorization_pow] at hf
  simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    hp.factorization_self] at hf
  omega

private lemma isSquare_of_coprime_mul_eq_sq {a b n : ℕ} (hcop : a.Coprime b)
    (h : a * b = n ^ 2) : ∃ x : ℕ, a = x ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by norm_num⟩
  rcases eq_or_ne b 0 with rfl | hb
  · simp [Nat.coprime_zero_right] at hcop
    exact ⟨1, by simp [hcop]⟩
  have hn : n ≠ 0 := by
    intro hn0
    rw [hn0] at h
    exact mul_ne_zero ha hb (by simpa using h)
  have heven : ∀ p, Even (a.factorization p) := by
    intro p
    by_cases hpa : p ∈ a.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
      have hdvd_a : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
      have hndvd_b : ¬ p ∣ b := fun hdvd_b =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_a hdvd_b)
      have hfb : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd_b
      have hf := congrArg (fun m => m.factorization p) h
      rw [Nat.factorization_mul ha hb, Nat.factorization_pow] at hf
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hfb, add_zero] at hf
      exact ⟨n.factorization p, by omega⟩
    · have hfa : a.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpa)
      exact ⟨0, by omega⟩
  refine ⟨a.factorization.prod (fun p k => p ^ (k / 2)), ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha]
  simp only [Finsupp.prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul]
  obtain ⟨k, hk⟩ := heven p
  congr 1
  omega

private lemma coprime_mul_eq_sq {a b n : ℕ} (hcop : a.Coprime b)
    (h : a * b = n ^ 2) : ∃ x y : ℕ, a = x ^ 2 ∧ b = y ^ 2 := by
  obtain ⟨x, hx⟩ := isSquare_of_coprime_mul_eq_sq hcop h
  obtain ⟨y, hy⟩ := isSquare_of_coprime_mul_eq_sq hcop.symm (mul_comm a b ▸ h)
  exact ⟨x, y, hx, hy⟩

private lemma coprime_of_sq_coprime {a b : ℕ} (h : (a ^ 2).Coprime (b ^ 2)) : a.Coprime b :=
  (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) a b).mp
    ((Nat.coprime_pow_right_iff (by norm_num : 0 < 2) (a ^ 2) b).mp h)

private lemma eq_of_sq_eq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b :=
  Nat.pow_left_injective (by norm_num : 2 ≠ 0) h

private lemma coprime_mul_eq_mul_split {c d p q : ℕ}
    (hcd : c.Coprime d) (hpq : p.Coprime q) (h : c * d = p * q) :
    ∃ A B C D : ℕ, c = A * B ∧ d = C * D ∧ p = A * C ∧ q = B * D ∧
      A.Coprime D ∧ B.Coprime C := by
  let A := c.gcd p
  let B := c.gcd q
  let C := d.gcd p
  let D := d.gcd q
  have hc : A * B = c := by
    dsimp only [A, B]
    rw [← hpq.gcd_mul c, ← h, Nat.gcd_eq_left (dvd_mul_right c d)]
  have hd : C * D = d := by
    dsimp only [C, D]
    rw [← hpq.gcd_mul d, ← h, Nat.gcd_eq_left (dvd_mul_left d c)]
  have hp : A * C = p := by
    dsimp only [A, C]
    rw [Nat.gcd_comm c p, Nat.gcd_comm d p, ← hcd.gcd_mul p, h, Nat.gcd_eq_left (dvd_mul_right p q)]
  have hq : B * D = q := by
    dsimp only [B, D]
    rw [Nat.gcd_comm c q, Nat.gcd_comm d q, ← hcd.gcd_mul q, h, Nat.gcd_eq_left (dvd_mul_left q p)]
  have hAD : A.Coprime D :=
    hcd.coprime_dvd_left (Nat.gcd_dvd_left c p) |>.coprime_dvd_right (Nat.gcd_dvd_left d q)
  have hBC : B.Coprime C :=
    hcd.coprime_dvd_left (Nat.gcd_dvd_left c q) |>.coprime_dvd_right (Nat.gcd_dvd_left d p)
  exact ⟨A, B, C, D, hc.symm, hd.symm, hp.symm, hq.symm, hAD, hBC⟩

private lemma sq_mod_four_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  have hk : n = 2 * (n / 2) := by omega
  rw [hk]; ring_nf; omega

private lemma sq_mod_four_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  have hk : n = 2 * (n / 2) + 1 := by omega
  rw [hk]; ring_nf; omega

private lemma sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact Or.inl (sq_mod_four_of_even h)
  · exact Or.inr (sq_mod_four_of_odd h)

private lemma subcase_I1 {M S A B : ℕ} (_hM : 0 < M) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B)
    (hcop : M.Coprime S) (h1 : A ^ 2 + S ^ 2 = M ^ 2) (h2 : B ^ 2 + 4 * S ^ 2 = M ^ 2) :
    ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ c.Coprime d ∧
      c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = w ^ 2 ∧ c ^ 2 + d ^ 2 = M := by
  have hModd : M % 2 = 1 := by
    by_contra hMe
    have hM2 : M % 2 = 0 := by omega
    have hSodd : S % 2 = 1 := by
      by_contra hSe
      have := hcop.gcd_eq_one ▸ Nat.dvd_gcd (show 2 ∣ M by omega) (show 2 ∣ S by omega)
      omega
    have hA4 := sq_mod_four A
    have hS4 := sq_mod_four_of_odd hSodd
    have hM4 := sq_mod_four_of_even hM2
    omega
  have hBodd : B % 2 = 1 := by
    by_contra hBe
    have hB4 := sq_mod_four_of_even (show B % 2 = 0 by omega)
    have hM4 := sq_mod_four_of_odd hModd
    omega
  have hBM : B < M := by
    by_contra h
    have : M ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  let x := (M - B) / 2
  let y := (M + B) / 2
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  have hxy_add : x + y = M := by omega
  have hxy_sub : y - x = B := by omega
  have hxy_mul : x * y = S ^ 2 := by
    have h4 : 4 * (x * y) = 4 * S ^ 2 := by
      have hx2 : (2 * (x : ℤ)) = (M : ℤ) - B := by
        have : 2 * x = M - B := by omega
        zify [hBM.le] at this; exact this
      have hy2 : (2 * (y : ℤ)) = (M : ℤ) + B := by
        have : 2 * y = M + B := by omega
        zify at this; exact this
      have hprod : (2 * (x : ℤ)) * (2 * (y : ℤ)) = ((M : ℤ) - B) * ((M : ℤ) + B) := by
        rw [hx2, hy2]
      have h2z : (B : ℤ) ^ 2 + 4 * (S : ℤ) ^ 2 = (M : ℤ) ^ 2 := by exact_mod_cast h2
      have hz : 4 * ((x : ℤ) * y) = 4 * (S : ℤ) ^ 2 := by linear_combination hprod - h2z
      exact_mod_cast hz
    omega
  have hxy_cop : x.Coprime y := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    set g := x.gcd y
    have hg_M : g ∣ M := hxy_add ▸ dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    have hg2_S2 : g ^ 2 ∣ S ^ 2 := by
      rw [← hxy_mul, sq]
      exact mul_dvd_mul (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    have hg_S : g ∣ S := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hg2_S2
    have hg_1 : g ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_M hg_S
    exact hg1 (Nat.dvd_one.mp hg_1)
  obtain ⟨c, d, hc, hd⟩ := coprime_mul_eq_sq hxy_cop hxy_mul
  have hcpos : 0 < c := by by_contra h0; simp [show c = 0 by omega] at hc; omega
  have hdpos : 0 < d := by by_contra h0; simp [show d = 0 by omega] at hd; omega
  have hcd_cop : c.Coprime d := coprime_of_sq_coprime (hc ▸ hd ▸ hxy_cop)
  have hM_eq : c ^ 2 + d ^ 2 = M := by rw [← hc, ← hd, hxy_add]
  have hS_eq : c * d = S := eq_of_sq_eq (by
    calc (c * d) ^ 2 = c ^ 2 * d ^ 2 := by ring
      _ = x * y := by rw [← hc, ← hd]
      _ = S ^ 2 := hxy_mul)
  have hquart : c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = A ^ 2 := by
    have h1z : (A : ℤ) ^ 2 + (S : ℤ) ^ 2 = (M : ℤ) ^ 2 := by exact_mod_cast h1
    have hMz : (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = M := by exact_mod_cast hM_eq
    have hSz : (c : ℤ) * d = S := by exact_mod_cast hS_eq
    have hqz : (c : ℤ) ^ 4 + (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + (d : ℤ) ^ 4 = (A : ℤ) ^ 2 := by
      linear_combination ((c : ℤ) ^ 2 + (d : ℤ) ^ 2 + M) * hMz - ((c : ℤ) * d + S) * hSz - h1z
    exact_mod_cast hqz
  exact ⟨c, d, A, hcpos, hdpos, hA, hcd_cop, hquart, hM_eq⟩

private lemma subcase_I3 {m s A B : ℕ} (hm : 0 < m) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hcop : m.Coprime s) (hABcop : A.Coprime B)
    (h1 : 3 * A ^ 2 + s ^ 2 = m ^ 2) (h2 : 3 * B ^ 2 + 4 * s ^ 2 = m ^ 2) :
    ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ c.Coprime d ∧
      c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = w ^ 2 ∧ c ^ 2 + d ^ 2 ≤ m := by
  have hm_even : m % 2 = 0 := by
    by_contra hmo
    have hm4 := sq_mod_four_of_odd (show m % 2 = 1 by omega)
    have hB4 := sq_mod_four B
    have h2mod : (3 * B ^ 2 + 4 * s ^ 2) % 4 = m ^ 2 % 4 := congrArg (· % 4) h2
    omega
  have hs_odd : s % 2 = 1 := by
    by_contra hse
    have := hcop.gcd_eq_one ▸ Nat.dvd_gcd (show 2 ∣ m by omega) (show 2 ∣ s by omega)
    omega
  have hB_even : B % 2 = 0 := by
    by_contra hBo
    have hB4 := sq_mod_four_of_odd (show B % 2 = 1 by omega)
    have hm4 := sq_mod_four_of_even hm_even
    have h2mod : (3 * B ^ 2 + 4 * s ^ 2) % 4 = m ^ 2 % 4 := congrArg (· % 4) h2
    omega
  let m1 := m / 2
  let B1 := B / 2
  have hm1 : 2 * m1 = m := by omega
  have hB1 : 2 * B1 = B := by omega
  have hm1_pos : 0 < m1 := by omega
  have hB1_pos : 0 < B1 := by omega
  have hAsB1 : s ^ 2 + 4 * B1 ^ 2 = A ^ 2 := by
    have h3 : 3 * A ^ 2 = 3 * B ^ 2 + 3 * s ^ 2 := by omega
    have h4 : A ^ 2 = B ^ 2 + s ^ 2 := by omega
    rw [← hB1] at h4
    linarith [show (2 * B1) ^ 2 = 4 * B1 ^ 2 by ring]
  have hm1_eq : s ^ 2 + 3 * B1 ^ 2 = m1 ^ 2 := by
    have : 4 * m1 ^ 2 = 4 * (s ^ 2 + 3 * B1 ^ 2) := by
      calc 4 * m1 ^ 2 = (2 * m1) ^ 2 := by ring
        _ = m ^ 2 := by rw [hm1]
        _ = 3 * B ^ 2 + 4 * s ^ 2 := h2.symm
        _ = 3 * (2 * B1) ^ 2 + 4 * s ^ 2 := by rw [hB1]
        _ = 4 * (s ^ 2 + 3 * B1 ^ 2) := by ring
    omega
  have hAodd : A % 2 = 1 := by
    by_contra hAe
    have hA4 := sq_mod_four_of_even (show A % 2 = 0 by omega)
    have hs4 := sq_mod_four_of_odd hs_odd
    omega
  have hAs_cop : A.Coprime s := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    set r := A.gcd s
    have hp := Nat.minFac_prime hg1
    have hpr : r.minFac ∣ r := Nat.minFac_dvd r
    have hpA : r.minFac ∣ A := dvd_trans hpr (Nat.gcd_dvd_left A s)
    have hps : r.minFac ∣ s := dvd_trans hpr (Nat.gcd_dvd_right A s)
    have hp2 : r.minFac ≠ 2 := by intro h2'; rw [h2'] at hps; omega
    have hp4B1 : r.minFac ∣ 4 * B1 ^ 2 := by
      have : 4 * B1 ^ 2 = A ^ 2 - s ^ 2 := by omega
      rw [this]
      exact Nat.dvd_sub (dvd_trans hpA (dvd_pow_self A (by norm_num)))
        (dvd_trans hps (dvd_pow_self s (by norm_num)))
    have hpB1 : r.minFac ∣ B1 := by
      rcases hp.dvd_mul.mp hp4B1 with h4 | hB2
      · have : r.minFac ∣ 2 := hp.dvd_of_dvd_pow (show r.minFac ∣ 2 ^ 2 by simpa using h4)
        have := Nat.le_of_dvd (by norm_num) this
        have := hp.two_le
        omega
      · exact hp.dvd_of_dvd_pow hB2
    have hpB : r.minFac ∣ B := by rw [← hB1]; exact dvd_mul_of_dvd_right hpB1 2
    exact hp.not_dvd_one (hABcop.gcd_eq_one ▸ Nat.dvd_gcd hpA hpB)
  have hsA : s < A := by
    by_contra h
    have : A ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  let x := (A - s) / 2
  let y := (A + s) / 2
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  have hxy_add : x + y = A := by omega
  have hxy_sub : y - x = s := by omega
  have hxy_mul : x * y = B1 ^ 2 := by
    have h4 : 4 * (x * y) = 4 * B1 ^ 2 := by
      have hx2 : (2 * (x : ℤ)) = (A : ℤ) - s := by
        have : 2 * x = A - s := by omega
        zify [hsA.le] at this; exact this
      have hy2 : (2 * (y : ℤ)) = (A : ℤ) + s := by
        have : 2 * y = A + s := by omega
        zify at this; exact this
      have hprod : (2 * (x : ℤ)) * (2 * (y : ℤ)) = ((A : ℤ) - s) * ((A : ℤ) + s) := by
        rw [hx2, hy2]
      have hAz : (s : ℤ) ^ 2 + 4 * (B1 : ℤ) ^ 2 = (A : ℤ) ^ 2 := by exact_mod_cast hAsB1
      have hz : 4 * ((x : ℤ) * y) = 4 * (B1 : ℤ) ^ 2 := by linear_combination hprod - hAz
      exact_mod_cast hz
    omega
  have hxy_cop : x.Coprime y := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hr1
    set r := x.gcd y
    have hrA : r ∣ A := hxy_add ▸ dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    have hrs : r ∣ s := by
      rw [← hxy_sub]
      exact Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)
    exact hr1 (Nat.dvd_one.mp (hAs_cop.gcd_eq_one ▸ Nat.dvd_gcd hrA hrs))
  obtain ⟨c, d, hc, hd⟩ := coprime_mul_eq_sq hxy_cop hxy_mul
  have hcpos : 0 < c := by by_contra h0; simp [show c = 0 by omega] at hc; omega
  have hdpos : 0 < d := by by_contra h0; simp [show d = 0 by omega] at hd; omega
  have hcd_cop : c.Coprime d := coprime_of_sq_coprime (hc ▸ hd ▸ hxy_cop)
  have hB1_eq : c * d = B1 := eq_of_sq_eq (by
    calc (c * d) ^ 2 = c ^ 2 * d ^ 2 := by ring
      _ = x * y := by rw [← hc, ← hd]
      _ = B1 ^ 2 := hxy_mul)
  have hs_eq : (d : ℤ) ^ 2 - (c : ℤ) ^ 2 = s := by
    have hxy : x ≤ y := by omega
    have hsub : (y : ℤ) - x = s := by zify [hxy] at hxy_sub; exact hxy_sub
    have hcz : (x : ℤ) = (c : ℤ) ^ 2 := by exact_mod_cast hc
    have hdz : (y : ℤ) = (d : ℤ) ^ 2 := by exact_mod_cast hd
    linarith
  have hquart : c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = m1 ^ 2 := by
    have hm1z : (s : ℤ) ^ 2 + 3 * (B1 : ℤ) ^ 2 = (m1 : ℤ) ^ 2 := by exact_mod_cast hm1_eq
    have hB1z : (c : ℤ) * d = B1 := by exact_mod_cast hB1_eq
    have hqz : (c : ℤ) ^ 4 + (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + (d : ℤ) ^ 4 = (m1 : ℤ) ^ 2 := by
      linear_combination ((d : ℤ) ^ 2 - (c : ℤ) ^ 2 + s) * hs_eq +
        3 * ((c : ℤ) * d + B1) * hB1z + hm1z
    exact_mod_cast hqz
  have hle : c ^ 2 + d ^ 2 ≤ m := by
    have hAm : A ≤ m := by
      by_contra h
      have : m ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    rw [← hc, ← hd, hxy_add]
    exact hAm
  exact ⟨c, d, m1, hcpos, hdpos, hm1_pos, hcd_cop, hquart, hle⟩

private lemma region_I {m s n : ℕ} (hm : 0 < m) (hs : 0 < s) (_hn : 0 < n)
    (hcop : m.Coprime s) (hbig : 2 * s < m)
    (heq : ((m : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) = (n : ℤ) ^ 2) :
    ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ c.Coprime d ∧
      c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = w ^ 2 ∧ c ^ 2 + d ^ 2 ≤ m := by
  let U := m ^ 2 - s ^ 2
  let V := m ^ 2 - 4 * s ^ 2
  have hs2_lt : s ^ 2 < m ^ 2 := by nlinarith
  have h4s2_lt : 4 * s ^ 2 < m ^ 2 := by nlinarith
  have hUpos : 0 < U := by dsimp only [U]; omega
  have hVpos : 0 < V := by dsimp only [V]; omega
  have hUV : U * V = n ^ 2 := by
    have h1 : (U : ℤ) = (m : ℤ) ^ 2 - (s : ℤ) ^ 2 := by
      dsimp only [U]; rw [Nat.cast_sub hs2_lt.le]; push_cast; ring
    have h2 : (V : ℤ) = (m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2 := by
      dsimp only [V]; rw [Nat.cast_sub h4s2_lt.le]; push_cast; ring
    zify
    rw [h1, h2, heq]
  have hdiff : V + 3 * s ^ 2 = U := by dsimp only [U, V]; omega
  set g := U.gcd V
  have hg_dvd3 : g ∣ 3 := by
    have hgU : g ∣ U := Nat.gcd_dvd_left U V
    have hgV : g ∣ V := Nat.gcd_dvd_right U V
    have hg3s : g ∣ 3 * s ^ 2 := (Nat.dvd_add_right hgV).mp (hdiff.symm ▸ hgU)
    have hg_cop_s : g.Coprime (s ^ 2) := by
      refine Nat.Coprime.pow_right 2 ?_
      rw [Nat.coprime_iff_gcd_eq_one]
      set r := g.gcd s
      have hrU : r ∣ U := dvd_trans (Nat.gcd_dvd_left g s) hgU
      have hrs : r ∣ s := Nat.gcd_dvd_right g s
      have hrm2 : r ∣ m ^ 2 := by
        have hadd : U + s ^ 2 = m ^ 2 := by dsimp only [U]; omega
        rw [← hadd]
        exact dvd_add hrU (dvd_trans hrs (dvd_pow_self s (by norm_num)))
      by_contra hr1
      have hp := Nat.minFac_prime hr1
      have hpr : r.minFac ∣ r := Nat.minFac_dvd r
      have hps : r.minFac ∣ s := dvd_trans hpr hrs
      have hpm : r.minFac ∣ m := hp.dvd_of_dvd_pow (dvd_trans hpr hrm2)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hps)
    exact hg_cop_s.dvd_of_dvd_mul_right hg3s
  have hg_cases : g = 1 ∨ g = 3 := by
    have := Nat.le_of_dvd (by norm_num) hg_dvd3
    have hpos : 0 < g := Nat.gcd_pos_of_pos_left V hUpos
    rcases (show g = 1 ∨ g = 2 ∨ g = 3 by omega) with h | h | h
    · exact Or.inl h
    · rw [h] at hg_dvd3; norm_num at hg_dvd3
    · exact Or.inr h
  rcases hg_cases with hg1 | hg3
  · obtain ⟨A, B, hAeq, hBeq⟩ := coprime_mul_eq_sq hg1 hUV
    have hApos : 0 < A := by by_contra h0; simp [show A = 0 by omega] at hAeq; omega
    have hBpos : 0 < B := by by_contra h0; simp [show B = 0 by omega] at hBeq; omega
    have h1 : A ^ 2 + s ^ 2 = m ^ 2 := by dsimp only [U] at hAeq; omega
    have h2 : B ^ 2 + 4 * s ^ 2 = m ^ 2 := by dsimp only [V] at hBeq; omega
    obtain ⟨c, d, w, hc, hd, hw, hcd, hq, he⟩ := subcase_I1 hm hs hApos hBpos hcop h1 h2
    exact ⟨c, d, w, hc, hd, hw, hcd, hq, he.le⟩
  · have h3U : 3 ∣ U := hg3 ▸ Nat.gcd_dvd_left U V
    have h3V : 3 ∣ V := hg3 ▸ Nat.gcd_dvd_right U V
    have h3n : 3 ∣ n := Nat.prime_three.dvd_of_dvd_pow (hUV ▸ dvd_mul_of_dvd_left h3U V)
    let U' := U / 3
    let V' := V / 3
    let n' := n / 3
    have hU' : 3 * U' = U := Nat.mul_div_cancel' h3U
    have hV' : 3 * V' = V := Nat.mul_div_cancel' h3V
    have hn' : 3 * n' = n := Nat.mul_div_cancel' h3n
    have hcop' : U'.Coprime V' := by
      have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left V hUpos)
      simpa only [g, hg3] using this
    have hUV' : U' * V' = n' ^ 2 := by
      have : 9 * (U' * V') = 9 * n' ^ 2 := by
        calc 9 * (U' * V') = (3 * U') * (3 * V') := by ring
          _ = U * V := by rw [hU', hV']
          _ = n ^ 2 := hUV
          _ = (3 * n') ^ 2 := by rw [← hn']
          _ = 9 * n' ^ 2 := by ring
      omega
    obtain ⟨A, B, hAeq, hBeq⟩ := coprime_mul_eq_sq hcop' hUV'
    have hApos : 0 < A := by by_contra h0; simp [show A = 0 by omega] at hAeq; omega
    have hBpos : 0 < B := by by_contra h0; simp [show B = 0 by omega] at hBeq; omega
    have hABcop : A.Coprime B := coprime_of_sq_coprime (hAeq ▸ hBeq ▸ hcop')
    have h1 : 3 * A ^ 2 + s ^ 2 = m ^ 2 := by dsimp only [U] at hU'; omega
    have h2 : 3 * B ^ 2 + 4 * s ^ 2 = m ^ 2 := by dsimp only [V] at hV'; omega
    exact subcase_I3 hm hs hApos hBpos hcop hABcop h1 h2

private lemma region_II {m s n : ℕ} (hm : 0 < m) (hs : 0 < s) (_hn : 0 < n)
    (hcop : m.Coprime s) (hsmall : m < s)
    (heq : ((m : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) = (n : ℤ) ^ 2) :
    ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ c.Coprime d ∧
      c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = w ^ 2 ∧ c ^ 2 + d ^ 2 ≤ 2 * s := by
  let U := s ^ 2 - m ^ 2
  let V := 4 * s ^ 2 - m ^ 2
  have hm2_lt : m ^ 2 < s ^ 2 := by nlinarith
  have hm2_lt4 : m ^ 2 < 4 * s ^ 2 := by nlinarith
  have hUpos : 0 < U := by dsimp only [U]; omega
  have hVpos : 0 < V := by dsimp only [V]; omega
  have hUV : U * V = n ^ 2 := by
    have h1 : (U : ℤ) = (s : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
      dsimp only [U]; rw [Nat.cast_sub hm2_lt.le]; push_cast; ring
    have h2 : (V : ℤ) = 4 * (s : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
      dsimp only [V]; rw [Nat.cast_sub hm2_lt4.le]; push_cast; ring
    zify
    rw [h1, h2]
    linear_combination heq
  have hdiff : U + 3 * s ^ 2 = V := by dsimp only [U, V]; omega
  set g := U.gcd V
  have hg_dvd3 : g ∣ 3 := by
    have hgU : g ∣ U := Nat.gcd_dvd_left U V
    have hgV : g ∣ V := Nat.gcd_dvd_right U V
    have hg3s : g ∣ 3 * s ^ 2 := (Nat.dvd_add_right hgU).mp (hdiff.symm ▸ hgV)
    have hg_cop_s : g.Coprime (s ^ 2) := by
      refine Nat.Coprime.pow_right 2 ?_
      rw [Nat.coprime_iff_gcd_eq_one]
      set r := g.gcd s
      have hrU : r ∣ U := dvd_trans (Nat.gcd_dvd_left g s) hgU
      have hrs : r ∣ s := Nat.gcd_dvd_right g s
      have hrm2 : r ∣ m ^ 2 := by
        have hsub : m ^ 2 = s ^ 2 - U := by dsimp only [U]; omega
        rw [hsub]
        exact Nat.dvd_sub (dvd_trans hrs (dvd_pow_self s (by norm_num))) hrU
      by_contra hr1
      have hp := Nat.minFac_prime hr1
      have hpr : r.minFac ∣ r := Nat.minFac_dvd r
      have hps : r.minFac ∣ s := dvd_trans hpr hrs
      have hpm : r.minFac ∣ m := hp.dvd_of_dvd_pow (dvd_trans hpr hrm2)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hps)
    exact hg_cop_s.dvd_of_dvd_mul_right hg3s
  have hg_cases : g = 1 ∨ g = 3 := by
    have := Nat.le_of_dvd (by norm_num) hg_dvd3
    have hpos : 0 < g := Nat.gcd_pos_of_pos_left V hUpos
    rcases (show g = 1 ∨ g = 2 ∨ g = 3 by omega) with h | h | h
    · exact Or.inl h
    · rw [h] at hg_dvd3; norm_num at hg_dvd3
    · exact Or.inr h
  rcases hg_cases with hg1 | hg3
  · obtain ⟨A, B, hAeq, hBeq⟩ := coprime_mul_eq_sq hg1 hUV
    have hApos : 0 < A := by by_contra h0; simp [show A = 0 by omega] at hAeq; omega
    have hBpos : 0 < B := by by_contra h0; simp [show B = 0 by omega] at hBeq; omega
    have h1 : A ^ 2 + m ^ 2 = s ^ 2 := by dsimp only [U] at hAeq; omega
    have h2 : B ^ 2 + m ^ 2 = 4 * s ^ 2 := by dsimp only [V] at hBeq; omega
    have hm_even : m % 2 = 0 := by
      by_contra hmo
      have hm4 := sq_mod_four_of_odd (show m % 2 = 1 by omega)
      have hB4 := sq_mod_four B
      have h2mod : (B ^ 2 + m ^ 2) % 4 = (4 * s ^ 2) % 4 := congrArg (· % 4) h2
      omega
    let m1 := m / 2
    have hm1 : 2 * m1 = m := by omega
    have hm1_pos : 0 < m1 := by omega
    have hB_even : B % 2 = 0 := by
      by_contra hBo
      have hB4 := sq_mod_four_of_odd (show B % 2 = 1 by omega)
      have hm4 := sq_mod_four_of_even hm_even
      have h2mod : (B ^ 2 + m ^ 2) % 4 = (4 * s ^ 2) % 4 := congrArg (· % 4) h2
      omega
    let B1 := B / 2
    have hB1 : 2 * B1 = B := by omega
    have hB1_pos : 0 < B1 := by omega
    have hcop1 : s.Coprime m1 := hcop.symm.coprime_dvd_right ⟨2, by omega⟩
    have heq1 : B1 ^ 2 + m1 ^ 2 = s ^ 2 := by
      have : 4 * (B1 ^ 2 + m1 ^ 2) = 4 * s ^ 2 := by
        calc 4 * (B1 ^ 2 + m1 ^ 2) = (2 * B1) ^ 2 + (2 * m1) ^ 2 := by ring
          _ = B ^ 2 + m ^ 2 := by rw [hB1, hm1]
          _ = 4 * s ^ 2 := h2
      omega
    have heq2 : A ^ 2 + 4 * m1 ^ 2 = s ^ 2 := by
      calc A ^ 2 + 4 * m1 ^ 2 = A ^ 2 + (2 * m1) ^ 2 := by ring
        _ = A ^ 2 + m ^ 2 := by rw [hm1]
        _ = s ^ 2 := h1
    obtain ⟨c, d, w, hc, hd, hw, hcd, hq, hle⟩ :=
      subcase_I1 hs hm1_pos hB1_pos hApos hcop1 heq1 heq2
    exact ⟨c, d, w, hc, hd, hw, hcd, hq, by omega⟩
  · have h3U : 3 ∣ U := hg3 ▸ Nat.gcd_dvd_left U V
    have h3V : 3 ∣ V := hg3 ▸ Nat.gcd_dvd_right U V
    have h3n : 3 ∣ n := Nat.prime_three.dvd_of_dvd_pow (hUV ▸ dvd_mul_of_dvd_left h3U V)
    let U' := U / 3
    let V' := V / 3
    let n' := n / 3
    have hU' : 3 * U' = U := Nat.mul_div_cancel' h3U
    have hV' : 3 * V' = V := Nat.mul_div_cancel' h3V
    have hn' : 3 * n' = n := Nat.mul_div_cancel' h3n
    have hcop' : U'.Coprime V' := by
      have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left V hUpos)
      simpa only [g, hg3] using this
    have hUV' : U' * V' = n' ^ 2 := by
      have : 9 * (U' * V') = 9 * n' ^ 2 := by
        calc 9 * (U' * V') = (3 * U') * (3 * V') := by ring
          _ = U * V := by rw [hU', hV']
          _ = n ^ 2 := hUV
          _ = (3 * n') ^ 2 := by rw [← hn']
          _ = 9 * n' ^ 2 := by ring
      omega
    obtain ⟨A, B, hAeq, hBeq⟩ := coprime_mul_eq_sq hcop' hUV'
    have hApos : 0 < A := by by_contra h0; simp [show A = 0 by omega] at hAeq; omega
    have hBpos : 0 < B := by by_contra h0; simp [show B = 0 by omega] at hBeq; omega
    have hBAcop : B.Coprime A := (coprime_of_sq_coprime (hAeq ▸ hBeq ▸ hcop')).symm
    have h1 : 3 * A ^ 2 + m ^ 2 = s ^ 2 := by dsimp only [U] at hU'; omega
    have h2 : 3 * B ^ 2 + m ^ 2 = 4 * s ^ 2 := by dsimp only [V] at hV'; omega
    have heq1 : s ^ 2 + A ^ 2 = B ^ 2 := by omega
    have heq2 : m ^ 2 + 4 * A ^ 2 = B ^ 2 := by omega
    obtain ⟨c, d, w, hc, hd, hw, hcd, hq, hle⟩ :=
      subcase_I1 hBpos hApos hs hm hBAcop heq1 heq2
    have hB2s : B ≤ 2 * s := by
      by_contra h
      have : (2 * s) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    exact ⟨c, d, w, hc, hd, hw, hcd, hq, hle ▸ hB2s⟩

private lemma step_from_quartic {m s n : ℕ} (hm : 0 < m) (hs : 0 < s) (hn : 0 < n)
    (hcop : m.Coprime s)
    (heq : ((m : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) = (n : ℤ) ^ 2) :
    ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ c.Coprime d ∧
      c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = w ^ 2 ∧ c ^ 2 + d ^ 2 ≤ max m (2 * s) := by
  have hregion : 2 * s < m ∨ m < s := by
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2⟩ := hno
    have hm1 : (s : ℤ) ≤ m := by exact_mod_cast h2
    have hm2 : (m : ℤ) ≤ 2 * s := by exact_mod_cast h1
    have hpos : 0 ≤ (m : ℤ) ^ 2 - (s : ℤ) ^ 2 := by nlinarith
    have hneg : (m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2 ≤ 0 := by nlinarith
    have hprod : ((m : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos hneg
    have hn2 : (0 : ℤ) < (n : ℤ) ^ 2 := by positivity
    linarith
  rcases hregion with hbig | hsmall
  · obtain ⟨c, d, w, hc, hd, hw, hcd, hq, hle⟩ := region_I hm hs hn hcop hbig heq
    exact ⟨c, d, w, hc, hd, hw, hcd, hq, le_trans hle (le_max_left m (2 * s))⟩
  · obtain ⟨c, d, w, hc, hd, hw, hcd, hq, hle⟩ := region_II hm hs hn hcop hsmall heq
    exact ⟨c, d, w, hc, hd, hw, hcd, hq, le_trans hle (le_max_right m (2 * s))⟩

private lemma step_to_quartic_even {p q c' d' : ℕ} (hc' : 0 < c') (hd' : 0 < d')
    (hcop' : c'.Coprime d') (hpq_cop : p.Coprime q) (h2c' : 2 ∣ c')
    (hsum' : p ^ 2 + q ^ 2 = c' ^ 2 + d' ^ 2) (hprod' : 2 * (p * q) = c' * d') :
    ∃ m s n : ℕ, 0 < m ∧ 0 < s ∧ 0 < n ∧ m.Coprime s ∧
      ((m : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) = (n : ℤ) ^ 2 ∧
      max m (2 * s) < c' ^ 2 + d' ^ 2 := by
  obtain ⟨c1, hc1_eq⟩ := h2c'
  have hc1_pos : 0 < c1 := by omega
  have hc1d_cop : c1.Coprime d' := hcop'.coprime_dvd_left ⟨2, by omega⟩
  have hmul : c1 * d' = p * q := by
    have : 2 * (c1 * d') = 2 * (p * q) := by
      rw [hprod', hc1_eq]; ring
    omega
  obtain ⟨A, B, C, D, hAB, hCD, hAC, hBD, hAD, hBC⟩ :=
    coprime_mul_eq_mul_split hc1d_cop hpq_cop hmul
  have hApos : 0 < A := by by_contra h0; simp [show A = 0 by omega] at hAB; omega
  have hBpos : 0 < B := by by_contra h0; simp [show B = 0 by omega] at hAB; omega
  have hCpos : 0 < C := by by_contra h0; simp [show C = 0 by omega] at hCD; omega
  have hDpos : 0 < D := by by_contra h0; simp [show D = 0 by omega] at hCD; omega
  have hmain_z : (C : ℤ) ^ 2 * ((A : ℤ) ^ 2 - (D : ℤ) ^ 2) =
      (B : ℤ) ^ 2 * (4 * (A : ℤ) ^ 2 - (D : ℤ) ^ 2) := by
    have hs' : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c' : ℤ) ^ 2 + (d' : ℤ) ^ 2 := by exact_mod_cast hsum'
    have hc'z : (c' : ℤ) = 2 * ((A : ℤ) * B) := by exact_mod_cast (hc1_eq.trans (by rw [hAB]))
    have hd'z : (d' : ℤ) = (C : ℤ) * D := by exact_mod_cast hCD
    have hpz : (p : ℤ) = (A : ℤ) * C := by exact_mod_cast hAC
    have hqz : (q : ℤ) = (B : ℤ) * D := by exact_mod_cast hBD
    rw [hc'z, hd'z, hpz, hqz] at hs'
    linear_combination hs'
  have h4AD_ne : 4 * (A : ℤ) ^ 2 - (D : ℤ) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmain_z
    have h1 : (A : ℤ) ^ 2 - (D : ℤ) ^ 2 = -3 * (A : ℤ) ^ 2 := by linarith
    rw [h1] at hmain_z
    have hC2 : (0 : ℤ) < (C : ℤ) ^ 2 := by positivity
    have hA2 : (0 : ℤ) < (A : ℤ) ^ 2 := by positivity
    have hneg : (C : ℤ) ^ 2 * (-3 * (A : ℤ) ^ 2) < 0 := by nlinarith
    linarith
  have hC_dvd : (C : ℤ) ∣ 4 * (A : ℤ) ^ 2 - (D : ℤ) ^ 2 := by
    have hC_cop_B2 : IsCoprime (C : ℤ) ((B : ℤ) ^ 2) :=
      (Nat.isCoprime_iff_coprime.mpr hBC.symm).pow_right
    have hC_dvd_prod : (C : ℤ) ∣ (B : ℤ) ^ 2 * (4 * (A : ℤ) ^ 2 - (D : ℤ) ^ 2) :=
      ⟨(C : ℤ) * ((A : ℤ) ^ 2 - (D : ℤ) ^ 2), by linarith⟩
    exact hC_cop_B2.dvd_of_dvd_mul_left hC_dvd_prod
  obtain ⟨k, hk⟩ := hC_dvd
  have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; exact h4AD_ne hk
  have hC_ne : (C : ℤ) ≠ 0 := by positivity
  have hprod_eq : ((D : ℤ) ^ 2 - (A : ℤ) ^ 2) * ((D : ℤ) ^ 2 - 4 * (A : ℤ) ^ 2) =
      ((B : ℤ) * k) ^ 2 := by
    have hmulC : (C : ℤ) * (((D : ℤ) ^ 2 - (A : ℤ) ^ 2) * ((D : ℤ) ^ 2 - 4 * (A : ℤ) ^ 2)) =
        (C : ℤ) * ((B : ℤ) * k) ^ 2 := by
      have h1 : (C : ℤ) ^ 2 * ((A : ℤ) ^ 2 - (D : ℤ) ^ 2) = (B : ℤ) ^ 2 * ((C : ℤ) * k) := by
        rw [← hk]; exact hmain_z
      have h2 : (C : ℤ) * ((A : ℤ) ^ 2 - (D : ℤ) ^ 2) = (B : ℤ) ^ 2 * k := by
        apply mul_left_cancel₀ hC_ne
        linear_combination h1
      linear_combination (4 * (A : ℤ) ^ 2 - (D : ℤ) ^ 2) * h2 + (B : ℤ) ^ 2 * k * hk
    exact mul_left_cancel₀ hC_ne hmulC
  let n' := ((B : ℤ) * k).natAbs
  have hn'_pos : 0 < n' := Int.natAbs_pos.mpr (mul_ne_zero (by positivity) hk_ne)
  have hn'_sq : (n' : ℤ) ^ 2 = ((B : ℤ) * k) ^ 2 := by
    rw [show (n' : ℤ) = |(B : ℤ) * k| by simp [n'], sq_abs]
  have hD_lt : D < c' ^ 2 + d' ^ 2 := by
    have hDd : D ≤ d' := by rw [hCD]; exact Nat.le_mul_of_pos_left D hCpos
    have hd2 : d' ≤ d' ^ 2 := Nat.le_self_pow (by norm_num) d'
    have hc2 : 0 < c' ^ 2 := by positivity
    omega
  have h2A_lt : 2 * A < c' ^ 2 + d' ^ 2 := by
    have h2Ac : 2 * A ≤ c' := by
      rw [hc1_eq, hAB]
      have : A ≤ A * B := Nat.le_mul_of_pos_right A hBpos
      omega
    have hc2 : c' ≤ c' ^ 2 := Nat.le_self_pow (by norm_num) c'
    have hd2 : 0 < d' ^ 2 := by positivity
    omega
  exact ⟨D, A, n', hDpos, hApos, hn'_pos, hAD.symm, by rw [hn'_sq]; exact hprod_eq,
    max_lt hD_lt h2A_lt⟩

private lemma step_to_quartic {c d w : ℕ} (hc : 0 < c) (hd : 0 < d) (_hw : 0 < w)
    (hcop : c.Coprime d) (heq : c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = w ^ 2) :
    ∃ m s n : ℕ, 0 < m ∧ 0 < s ∧ 0 < n ∧ m.Coprime s ∧
      ((m : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) = (n : ℤ) ^ 2 ∧
      max m (2 * s) < c ^ 2 + d ^ 2 := by
  have hcd_le : c * d ≤ c ^ 2 + d ^ 2 := by nlinarith [sq_nonneg ((c : ℤ) - d)]
  let P := c ^ 2 + c * d + d ^ 2
  let Q := c ^ 2 + d ^ 2 - c * d
  have hPQ : P * Q = w ^ 2 := by
    have hPz : (P : ℤ) = (c : ℤ) ^ 2 + (c : ℤ) * d + (d : ℤ) ^ 2 := by push_cast [P]; ring
    have hQz : (Q : ℤ) = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 - (c : ℤ) * d := by
      dsimp only [Q]; rw [Nat.cast_sub hcd_le]; push_cast; ring
    have hz : (c : ℤ) ^ 4 + (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + (d : ℤ) ^ 4 = (w : ℤ) ^ 2 := by
      exact_mod_cast heq
    zify
    rw [hPz, hQz]
    linear_combination hz
  have hPodd : P % 2 = 1 := by
    have hnot : ¬ (c % 2 = 0 ∧ d % 2 = 0) := by
      rintro ⟨h1, h2⟩
      have := hcop.gcd_eq_one ▸ Nat.dvd_gcd (show 2 ∣ c by omega) (show 2 ∣ d by omega)
      omega
    rcases Nat.mod_two_eq_zero_or_one c with hc2 | hc2 <;>
      rcases Nat.mod_two_eq_zero_or_one d with hd2 | hd2
    · exact absurd ⟨hc2, hd2⟩ hnot
    · have hc' : c = 2 * (c / 2) := by omega
      have hd' : d = 2 * (d / 2) + 1 := by omega
      dsimp only [P]; rw [hc', hd']; ring_nf; omega
    · have hc' : c = 2 * (c / 2) + 1 := by omega
      have hd' : d = 2 * (d / 2) := by omega
      dsimp only [P]; rw [hc', hd']; ring_nf; omega
    · have hc' : c = 2 * (c / 2) + 1 := by omega
      have hd' : d = 2 * (d / 2) + 1 := by omega
      dsimp only [P]; rw [hc', hd']; ring_nf; omega
  have hQodd : Q % 2 = 1 := by
    have : Q + 2 * (c * d) = P := by dsimp only [P, Q]; omega
    omega
  have hPQ_cop : P.Coprime Q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    set g := P.gcd Q
    have hp := Nat.minFac_prime hg1
    have hpg : g.minFac ∣ g := Nat.minFac_dvd g
    have hpP : g.minFac ∣ P := dvd_trans hpg (Nat.gcd_dvd_left P Q)
    have hpQ : g.minFac ∣ Q := dvd_trans hpg (Nat.gcd_dvd_right P Q)
    have hp2 : g.minFac ≠ 2 := by intro h2; rw [h2] at hpP; omega
    have hp2cd : g.minFac ∣ 2 * (c * d) := by
      have : 2 * (c * d) = P - Q := by dsimp only [P, Q]; omega
      rw [this]
      exact Nat.dvd_sub hpP hpQ
    have hpcd : g.minFac ∣ c * d := by
      rcases hp.dvd_mul.mp hp2cd with h2 | hcd'
      · have := Nat.le_of_dvd (by norm_num) h2
        have := hp.two_le
        omega
      · exact hcd'
    rcases hp.dvd_mul.mp hpcd with hpc | hpd
    · have hpd2 : g.minFac ∣ d ^ 2 := by
        have : d ^ 2 = P - (c ^ 2 + c * d) := by dsimp only [P]; omega
        rw [this]
        exact Nat.dvd_sub hpP (dvd_add (dvd_trans hpc (dvd_pow_self c (by norm_num)))
          (dvd_mul_of_dvd_left hpc d))
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpc (hp.dvd_of_dvd_pow hpd2))
    · have hpc2 : g.minFac ∣ c ^ 2 := by
        have : c ^ 2 = P - (c * d + d ^ 2) := by dsimp only [P]; omega
        rw [this]
        exact Nat.dvd_sub hpP (dvd_add (dvd_mul_of_dvd_right hpd c)
          (dvd_trans hpd (dvd_pow_self d (by norm_num))))
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpc2) hpd)
  obtain ⟨u, v, hu, hv⟩ := coprime_mul_eq_sq hPQ_cop hPQ
  have hupos : 0 < u := by by_contra h0; simp [show u = 0 by omega] at hu; omega
  have hvpos : 0 < v := by by_contra h0; simp [show v = 0 by omega] at hv; omega
  have hvu : v < u := by
    by_contra h
    have hsq : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hcd_pos : 0 < c * d := Nat.mul_pos hc hd
    have hQP : Q < P := by dsimp only [P, Q]; omega
    omega
  have huodd : u % 2 = 1 := by
    by_contra h
    have := sq_mod_four_of_even (show u % 2 = 0 by omega)
    omega
  have hvodd : v % 2 = 1 := by
    by_contra h
    have := sq_mod_four_of_even (show v % 2 = 0 by omega)
    omega
  have huv_cop : u.Coprime v := coprime_of_sq_coprime (hu ▸ hv ▸ hPQ_cop)
  let p := (u + v) / 2
  let q := (u - v) / 2
  have hpq_add : p + q = u := by omega
  have hpq_sub : p - q = v := by omega
  have hpq_cop : p.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hr1
    set r := p.gcd q
    have hru : r ∣ u := hpq_add ▸ dvd_add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
    have hrv : r ∣ v := hpq_sub ▸ Nat.dvd_sub (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
    exact hr1 (Nat.dvd_one.mp (huv_cop.gcd_eq_one ▸ Nat.dvd_gcd hru hrv))
  have hqp : q ≤ p := by omega
  have h1z : ((p : ℤ) + q) ^ 2 = (c : ℤ) ^ 2 + (c : ℤ) * d + (d : ℤ) ^ 2 := by
    have : (p + q) ^ 2 = P := by rw [hpq_add, ← hu]
    zify at this; exact this
  have h2z : ((p : ℤ) - q) ^ 2 = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 - (c : ℤ) * d := by
    have : (p - q) ^ 2 = Q := by rw [hpq_sub, ← hv]
    have hQz : (Q : ℤ) = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 - (c : ℤ) * d := by
      dsimp only [Q]; rw [Nat.cast_sub hcd_le]; push_cast; ring
    have hsub : ((p - q : ℕ) : ℤ) = (p : ℤ) - q := by rw [Nat.cast_sub hqp]
    have hsq : ((p - q : ℕ) : ℤ) ^ 2 = (Q : ℤ) := by exact_mod_cast this
    rw [hsub, hQz] at hsq
    exact hsq
  have hsum_sq : p ^ 2 + q ^ 2 = c ^ 2 + d ^ 2 := by
    have hz : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
      linarith [show ((p : ℤ) + q) ^ 2 + ((p : ℤ) - q) ^ 2 = 2 * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2) by ring]
    exact_mod_cast hz
  have hprod : 2 * (p * q) = c * d := by
    have hz : 2 * ((p : ℤ) * q) = (c : ℤ) * d := by
      linarith [show ((p : ℤ) + q) ^ 2 - ((p : ℤ) - q) ^ 2 = 4 * ((p : ℤ) * q) by ring]
    exact_mod_cast hz
  have h2cd : 2 ∣ c ∨ 2 ∣ d := Nat.prime_two.dvd_mul.mp ⟨p * q, hprod.symm⟩
  rcases h2cd with h2c | h2d
  · exact step_to_quartic_even hc hd hcop hpq_cop h2c hsum_sq hprod
  · have h := step_to_quartic_even hd hc hcop.symm hpq_cop h2d (by linarith) (by linarith)
    simpa only [add_comm (d ^ 2) (c ^ 2)] using h

private lemma no_quartic_eul (c d w : ℕ) (hc : 0 < c) (hd : 0 < d) (hw : 0 < w)
    (hcop : c.Coprime d) (heq : c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = w ^ 2) : False := by
  have hmain : ∀ N : ℕ, ∀ c d w : ℕ, c ^ 2 + d ^ 2 = N → 0 < c → 0 < d → 0 < w →
      c.Coprime d → c ^ 4 + c ^ 2 * d ^ 2 + d ^ 4 = w ^ 2 → False := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro c d w hN hc hd hw hcop heq
      obtain ⟨m, s, n, hm, hs, hn, hms, hq, hlt⟩ := step_to_quartic hc hd hw hcop heq
      obtain ⟨c', d', w', hc', hd', hw', hcd', heq', hle⟩ := step_from_quartic hm hs hn hms hq
      exact ih (c' ^ 2 + d' ^ 2) (by omega) c' d' w' rfl hc' hd' hw' hcd' heq'
  exact hmain (c ^ 2 + d ^ 2) c d w rfl hc hd hw hcop heq

private lemma no_quartic_star {m s n : ℕ} (hm : 0 < m) (hs : 0 < s) (hn : 0 < n)
    (heq : ((m : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) = (n : ℤ) ^ 2) :
    False := by
  set g := m.gcd s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hm
  let m' := m / g
  let s' := s / g
  have hm' : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m s)
  have hs' : g * s' = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right m s)
  have hm'_pos : 0 < m' := by nlinarith
  have hs'_pos : 0 < s' := by nlinarith
  have hcop' : m'.Coprime s' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hg4_dvd : (g : ℤ) ^ 4 ∣ (n : ℤ) ^ 2 := by
    refine ⟨((m' : ℤ) ^ 2 - (s' : ℤ) ^ 2) * ((m' : ℤ) ^ 2 - 4 * (s' : ℤ) ^ 2), ?_⟩
    rw [← heq]
    have hm_z : (m : ℤ) = g * m' := by exact_mod_cast hm'.symm
    have hs_z : (s : ℤ) = g * s' := by exact_mod_cast hs'.symm
    rw [hm_z, hs_z]; ring
  have hg2_dvd : g ^ 2 ∣ n := by
    have hnat : (g ^ 2) ^ 2 ∣ n ^ 2 := by
      have : ((g ^ 2 : ℕ) : ℤ) ^ 2 ∣ (n : ℤ) ^ 2 := by
        simpa only [Nat.cast_pow, ← pow_mul] using hg4_dvd
      exact_mod_cast this
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat
  let n' := n / g ^ 2
  have hn' : g ^ 2 * n' = n := Nat.mul_div_cancel' hg2_dvd
  have hn'_pos : 0 < n' := by nlinarith
  have heq' : ((m' : ℤ) ^ 2 - (s' : ℤ) ^ 2) * ((m' : ℤ) ^ 2 - 4 * (s' : ℤ) ^ 2) = (n' : ℤ) ^ 2 := by
    have hg4_ne : (g : ℤ) ^ 4 ≠ 0 := by positivity
    apply mul_left_cancel₀ hg4_ne
    have hm_z : (m : ℤ) = g * m' := by exact_mod_cast hm'.symm
    have hs_z : (s : ℤ) = g * s' := by exact_mod_cast hs'.symm
    have hn_z : (n : ℤ) = (g : ℤ) ^ 2 * n' := by exact_mod_cast hn'.symm
    calc (g : ℤ) ^ 4 * (((m' : ℤ) ^ 2 - (s' : ℤ) ^ 2) * ((m' : ℤ) ^ 2 - 4 * (s' : ℤ) ^ 2))
        = ((g * m' : ℤ) ^ 2 - (g * s' : ℤ) ^ 2) * ((g * m' : ℤ) ^ 2 - 4 * (g * s' : ℤ) ^ 2) := by ring
      _ = ((m : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) := by rw [← hm_z, ← hs_z]
      _ = (n : ℤ) ^ 2 := heq
      _ = ((g : ℤ) ^ 2 * n') ^ 2 := by rw [hn_z]
      _ = (g : ℤ) ^ 4 * (n' : ℤ) ^ 2 := by ring
  obtain ⟨c, d, w, hc, hd, hw, hcd, hq, _⟩ := step_from_quartic hm'_pos hs'_pos hn'_pos hcop' heq'
  exact no_quartic_eul c d w hc hd hw hcd hq

private lemma no_norm_quartic {x y v : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (h : x ^ 4 + 34 * x ^ 2 * y ^ 2 + y ^ 4 = v ^ 2) : False := by
  have hv : 0 < v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    rw [hv0] at h
    have : 0 < x ^ 4 := by positivity
    omega
  let m : ℕ := v * (x ^ 2 + y ^ 2)
  let s : ℕ := 4 * x * y * ((x : ℤ) ^ 2 - (y : ℤ) ^ 2).natAbs
  let d1 : ℤ := (x : ℤ) ^ 4 + 10 * (x : ℤ) ^ 2 * (y : ℤ) ^ 2 + (y : ℤ) ^ 4
  let d2 : ℤ := (x : ℤ) ^ 4 - 14 * (x : ℤ) ^ 2 * (y : ℤ) ^ 2 + (y : ℤ) ^ 4
  have hm : 0 < m := by positivity
  have hs : 0 < s := by
    have hxy2 : (x : ℤ) ^ 2 - (y : ℤ) ^ 2 ≠ 0 := by
      intro h0
      have hsq : x ^ 2 = y ^ 2 := by exact_mod_cast (show (x : ℤ) ^ 2 = (y : ℤ) ^ 2 by linarith)
      exact hne (eq_of_sq_eq hsq)
    have : 0 < ((x : ℤ) ^ 2 - (y : ℤ) ^ 2).natAbs := Int.natAbs_pos.mpr hxy2
    positivity
  have hd1_pos : 0 < d1 := by positivity
  have hd2_ne : d2 ≠ 0 := by
    intro h0
    have h3 : ((x : ℤ) ^ 2 - 7 * (y : ℤ) ^ 2) ^ 2 = 3 * (4 * (y : ℤ) ^ 2) ^ 2 := by
      linear_combination h0
    have hnat : ((x : ℤ) ^ 2 - 7 * (y : ℤ) ^ 2).natAbs ^ 2 = 3 * (4 * y ^ 2) ^ 2 := by
      have : (((x : ℤ) ^ 2 - 7 * (y : ℤ) ^ 2).natAbs : ℤ) ^ 2 = 3 * (4 * (y : ℤ) ^ 2) ^ 2 := by
        simpa [sq_abs] using h3
      exact_mod_cast this
    have := no_sq_eq_prime_mul_sq Nat.prime_three hnat
    nlinarith
  let n : ℕ := (d1 * d2).natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (mul_ne_zero (ne_of_gt hd1_pos) hd2_ne)
  have hstar : ((m : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((m : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
    have hm_z : (m : ℤ) ^ 2 = ((x : ℤ) ^ 4 + 34 * (x : ℤ) ^ 2 * (y : ℤ) ^ 2 + (y : ℤ) ^ 4) *
        ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) ^ 2 := by
      have hv2 : (v : ℤ) ^ 2 = (x : ℤ) ^ 4 + 34 * (x : ℤ) ^ 2 * (y : ℤ) ^ 2 + (y : ℤ) ^ 4 := by
        exact_mod_cast h.symm
      calc (m : ℤ) ^ 2 = (v : ℤ) ^ 2 * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) ^ 2 := by push_cast [m]; ring
        _ = _ := by rw [hv2]
    have hs_z : (s : ℤ) ^ 2 = 16 * (x : ℤ) ^ 2 * (y : ℤ) ^ 2 * ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) ^ 2 := by
      have habs : ((((x : ℤ) ^ 2 - (y : ℤ) ^ 2).natAbs : ℤ)) ^ 2 = ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) ^ 2 := by
        rw [Int.natCast_natAbs, sq_abs]
      calc (s : ℤ) ^ 2 = 16 * (x : ℤ) ^ 2 * (y : ℤ) ^ 2 * ((((x : ℤ) ^ 2 - (y : ℤ) ^ 2).natAbs : ℤ)) ^ 2 := by
            push_cast [s]; ring
        _ = _ := by rw [habs]
    have hn_z : (n : ℤ) ^ 2 = (d1 * d2) ^ 2 := by
      rw [show (n : ℤ) = |(d1 * d2)| by simp [n], sq_abs]
    rw [hm_z, hs_z, hn_z]
    dsimp only [d1, d2]
    ring
  exact no_quartic_star hm hs hn hstar

private lemma rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 + 0 * r := by
  rw [zero_mul, add_zero]
  intro h
  have hnum : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hr := Rat.num_div_den r
    rw [← hr, div_pow, div_eq_iff (pow_ne_zero 2 hd)] at h
    exact h
  have hint : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have : (r.num.natAbs : ℤ) ^ 2 = 2 * (r.den : ℤ) ^ 2 := by simpa [sq_abs] using hint
    exact_mod_cast this
  have := no_sq_eq_prime_mul_sq Nat.prime_two hnat
  exact r.pos.ne' this

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) := ⟨rat_sq_ne_two⟩

private abbrev Q2 := QuadraticAlgebra ℚ 2 0

private abbrev embQ2 : ℚ →+* Q2 := algebraMap ℚ Q2

private lemma embQ2_re (q : ℚ) : (embQ2 q).re = q := rfl

private lemma embQ2_im (q : ℚ) : (embQ2 q).im = 0 := rfl

private lemma Q2_sq_re (z : Q2) : (z ^ 2).re = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp [sq]; ring

private lemma Q2_sq_im (z : Q2) : (z ^ 2).im = 2 * z.re * z.im := by
  simp [sq]; ring

private lemma rat_sq_eq_int {q : ℚ} {z : ℤ} (h : q ^ 2 = (z : ℚ)) :
    ∃ m : ℤ, m ^ 2 = z := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hr := Rat.num_div_den q
  rw [← hr, div_pow, div_eq_iff (pow_ne_zero 2 hd)] at h
  have hint : q.num ^ 2 = z * (q.den : ℤ) ^ 2 := by exact_mod_cast h
  have hdvd : q.den ∣ q.num.natAbs ^ 2 := by
    have : (q.den : ℤ) ∣ (q.num.natAbs : ℤ) ^ 2 := by
      refine ⟨z * q.den, ?_⟩
      rw [Int.natCast_natAbs, sq_abs]
      linear_combination hint
    exact_mod_cast this
  have hcop : q.den.Coprime (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
  have hden1 : q.den = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q.den) hdvd)
  rw [hden1] at hint
  exact ⟨q.num, by simpa using hint⟩

private lemma not_isSquare_disc {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    let D : ℚ := (a : ℚ) ^ 2 - (b : ℚ) ^ 2
    let P : ℚ := (a : ℚ) * (b : ℚ)
    let α : Q2 := ⟨3 * D, 2 * D⟩
    ¬ IsSquare (α ^ 2 + embQ2 (4 * P ^ 2)) := by
  intro D P α ⟨γ, hγ⟩
  have hα2 : α ^ 2 + embQ2 (4 * P ^ 2) = ⟨17 * D ^ 2 + 4 * P ^ 2, 12 * D ^ 2⟩ := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, Q2_sq_re, embQ2_re, α]; ring
    · simp only [QuadraticAlgebra.im_add, Q2_sq_im, embQ2_im, α]; ring
  have hnorm := congrArg QuadraticAlgebra.norm hγ
  rw [hα2, map_mul] at hnorm
  have hnorm_lhs : QuadraticAlgebra.norm (⟨17 * D ^ 2 + 4 * P ^ 2, 12 * D ^ 2⟩ : Q2) =
      16 * P ^ 4 + 136 * P ^ 2 * D ^ 2 + D ^ 4 := by
    simp [QuadraticAlgebra.norm_def]
    ring
  rw [hnorm_lhs, ← sq] at hnorm
  let x : ℕ := 2 * a * b
  let y : ℕ := ((a : ℤ) ^ 2 - (b : ℤ) ^ 2).natAbs
  have hx : 0 < x := by positivity
  have hy : 0 < y := by
    apply Int.natAbs_pos.mpr
    intro h0
    have hsq : a ^ 2 = b ^ 2 := by exact_mod_cast (show (a : ℤ) ^ 2 = (b : ℤ) ^ 2 by linarith)
    exact hne (eq_of_sq_eq hsq)
  have hxy_ne : x ≠ y := by
    intro hxy
    have hsq : ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 = (2 * (a : ℤ) * (b : ℤ)) ^ 2 := by
      have : (y : ℤ) ^ 2 = (x : ℤ) ^ 2 := by exact_mod_cast congrArg (· ^ 2) hxy.symm
      simpa [x, y, sq_abs] using this
    have h2 : ((a : ℤ) ^ 2 - 3 * (b : ℤ) ^ 2) ^ 2 = 2 * (2 * (b : ℤ) ^ 2) ^ 2 := by
      linear_combination hsq
    have hnat : ((a : ℤ) ^ 2 - 3 * (b : ℤ) ^ 2).natAbs ^ 2 = 2 * (2 * b ^ 2) ^ 2 := by
      have : (((a : ℤ) ^ 2 - 3 * (b : ℤ) ^ 2).natAbs : ℤ) ^ 2 = 2 * (2 * (b : ℤ) ^ 2) ^ 2 := by
        simpa [sq_abs] using h2
      exact_mod_cast this
    have := no_sq_eq_prime_mul_sq Nat.prime_two hnat
    nlinarith
  have hz : (QuadraticAlgebra.norm γ) ^ 2 =
      (((x ^ 4 + 34 * x ^ 2 * y ^ 2 + y ^ 4 : ℕ) : ℤ) : ℚ) := by
    rw [← hnorm]
    have hy2 : (y : ℚ) ^ 2 = D ^ 2 := by
      have : (y : ℤ) ^ 2 = ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 := by simp [y, sq_abs]
      have : ((y : ℤ) : ℚ) ^ 2 = (((a : ℤ) ^ 2 - (b : ℤ) ^ 2 : ℤ) : ℚ) ^ 2 := by exact_mod_cast this
      simpa [D] using this
    have hx_q : (x : ℚ) = 2 * P := by push_cast [x, P]; ring
    push_cast
    rw [hx_q, show (y : ℚ) ^ 4 = ((y : ℚ) ^ 2) ^ 2 by ring, hy2]
    ring
  obtain ⟨m, hm⟩ := rat_sq_eq_int hz
  have hnat : x ^ 4 + 34 * x ^ 2 * y ^ 2 + y ^ 4 = m.natAbs ^ 2 := by
    have : (m.natAbs : ℤ) ^ 2 = (x ^ 4 + 34 * x ^ 2 * y ^ 2 + y ^ 4 : ℕ) := by
      simpa [sq_abs] using hm
    exact_mod_cast this.symm
  exact no_norm_quartic hx hy hxy_ne hnat

private lemma irreducible_biquad {α : Q2} {P : ℚ} (hP : P ≠ 0)
    (hndisc : ¬ IsSquare (α ^ 2 + embQ2 (4 * P ^ 2))) :
    Irreducible (X ^ 4 + C α * X ^ 2 - C (embQ2 (P ^ 2)) : Q2[X]) := by
  set H : Q2[X] := X ^ 4 + C α * X ^ 2 - C (embQ2 (P ^ 2))
  have hlt_nat : (C α * X ^ 2 - C (embQ2 (P ^ 2)) : Q2[X]).natDegree <
      (X ^ 4 : Q2[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (C α * X ^ 2 - C (embQ2 (P ^ 2)) : Q2[X]).natDegree
        ≤ max (C α * X ^ 2 : Q2[X]).natDegree (C (embQ2 (P ^ 2)) : Q2[X]).natDegree :=
          natDegree_sub_le _ _
      _ ≤ max 2 0 := max_le_max (natDegree_C_mul_X_pow_le _ _) (by rw [natDegree_C])
      _ < 4 := by norm_num
  have hH_split : H = X ^ 4 + (C α * X ^ 2 - C (embQ2 (P ^ 2))) := by
    simp only [H, add_sub_assoc]
  have hdegH : H.natDegree = 4 := by
    rw [hH_split, natDegree_add_eq_left_of_natDegree_lt hlt_nat, natDegree_X_pow]
  have hmonH : H.Monic := by
    rw [hH_split]
    exact (monic_X_pow 4).add_of_left (degree_lt_degree hlt_nat)
  have hnotunit : ¬ IsUnit H := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff]
  refine ⟨hnotunit, ?_⟩
  intro A B hAB
  by_contra hneither
  push Not at hneither
  obtain ⟨hAnu, hBnu⟩ := hneither
  have hA0 : A ≠ 0 := fun h0 => by rw [h0, zero_mul] at hAB; exact hmonH.ne_zero hAB
  have hB0 : B ≠ 0 := fun h0 => by rw [h0, mul_zero] at hAB; exact hmonH.ne_zero hAB
  have hAd : 1 ≤ A.natDegree := by
    by_contra h0
    have hd0 : A.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hd0] at hAnu hA0
    exact hAnu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hA0)))
  have hBd : 1 ≤ B.natDegree := by
    by_contra h0
    have hd0 : B.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hd0] at hBnu hB0
    exact hBnu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hB0)))
  have hsumd : A.natDegree + B.natDegree = 4 := by
    rw [← natDegree_mul hA0 hB0, ← hAB, hdegH]
  have hC4 : embQ2 (4 * P ^ 2) = 4 * embQ2 (P ^ 2) := by rw [map_mul, map_ofNat]
  have no_deg1 : ∀ f : Q2[X], f ∣ H → f.natDegree = 1 → False := by
    intro f hf hdf
    obtain ⟨g, hg⟩ := hf
    have hf0 : f ≠ 0 := fun h0 => by rw [h0] at hdf; simp at hdf
    let r : Q2 := -(f.coeff 0) / f.leadingCoeff
    have hfeval : f.eval r = 0 := by
      have hf_eq : f = C f.leadingCoeff * X + C (f.coeff 0) := by
        apply Polynomial.ext
        intro n
        rcases n with _ | _ | n
        · simp
        · simp [leadingCoeff, hdf]
        · have : f.natDegree < n + 2 := by omega
          simp [coeff_eq_zero_of_natDegree_lt this]
      rw [hf_eq]
      simp only [eval_add, eval_mul, eval_C, eval_X, r]
      have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
      field_simp [hlc]
      ring
    have hHeval : H.eval r = 0 := by rw [hg, eval_mul, hfeval, zero_mul]
    simp only [H, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hHeval
    refine hndisc ⟨2 * r ^ 2 + α, ?_⟩
    rw [hC4]
    linear_combination -4 * hHeval
  rcases (show A.natDegree = 1 ∨ A.natDegree = 2 ∨ B.natDegree = 1 by omega) with hA1 | hA2 | hB1
  · exact no_deg1 A ⟨B, hAB⟩ hA1
  · have hB2 : B.natDegree = 2 := by omega
    let lcA := A.leadingCoeff
    have hlcA : lcA ≠ 0 := leadingCoeff_ne_zero.mpr hA0
    let A' := C lcA⁻¹ * A
    let B' := C lcA * B
    have hA'B' : H = A' * B' := by
      calc H = A * B := hAB
        _ = (C lcA⁻¹ * A) * (C lcA * B) := by
            rw [mul_assoc, mul_left_comm A (C lcA) B, ← mul_assoc (C lcA⁻¹) (C lcA),
              ← C_mul, inv_mul_cancel₀ hlcA, map_one, one_mul]
    have hA'd : A'.natDegree = 2 := by
      rw [natDegree_C_mul (inv_ne_zero hlcA), hA2]
    have hB'd : B'.natDegree = 2 := by
      rw [natDegree_C_mul hlcA, hB2]
    have hA'm : A'.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, show A.leadingCoeff = lcA from rfl,
        inv_mul_cancel₀ hlcA]
    have hB'm : B'.Monic := by
      have : H.leadingCoeff = A'.leadingCoeff * B'.leadingCoeff := by
        rw [hA'B', leadingCoeff_mul]
      rw [hmonH.leadingCoeff, hA'm.leadingCoeff, one_mul] at this
      exact this.symm
    let c1 := A'.coeff 1
    let d1 := A'.coeff 0
    let c2 := B'.coeff 1
    let d2 := B'.coeff 0
    have hA'eq : A' = X ^ 2 + C c1 * X + C d1 := by
      apply Polynomial.ext
      intro n
      rcases n with _ | _ | _ | n
      · simp [d1]
      · simp [c1]
      · simp [show A'.coeff 2 = 1 from by rw [← hA'd]; exact hA'm.leadingCoeff]
      · simp [coeff_eq_zero_of_natDegree_lt (show A'.natDegree < n + 3 by omega)]
    have hB'eq : B' = X ^ 2 + C c2 * X + C d2 := by
      apply Polynomial.ext
      intro n
      rcases n with _ | _ | _ | n
      · simp [d2]
      · simp [c2]
      · simp [show B'.coeff 2 = 1 from by rw [← hB'd]; exact hB'm.leadingCoeff]
      · simp [coeff_eq_zero_of_natDegree_lt (show B'.natDegree < n + 3 by omega)]
    have hexpand : H = X ^ 4 + C (c1 + c2) * X ^ 3 + C (d1 + d2 + c1 * c2) * X ^ 2 +
        C (c1 * d2 + c2 * d1) * X + C (d1 * d2) := by
      rw [hA'B', hA'eq, hB'eq]
      simp only [map_add, map_mul]
      ring
    have hcoeff3 : c1 + c2 = 0 := by
      have := congrArg (fun p => p.coeff 3) hexpand
      simp only [H, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      simpa using this.symm
    have hcoeff2 : d1 + d2 + c1 * c2 = α := by
      have := congrArg (fun p => p.coeff 2) hexpand
      simp only [H, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      simpa using this.symm
    have hcoeff1 : c1 * d2 + c2 * d1 = 0 := by
      have := congrArg (fun p => p.coeff 1) hexpand
      simp only [H, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      simpa using this.symm
    have hcoeff0 : d1 * d2 = -embQ2 (P ^ 2) := by
      have := congrArg (fun p => p.coeff 0) hexpand
      simp only [H, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      simpa using this.symm
    have hfact : c1 * (d2 - d1) = 0 := by linear_combination hcoeff1 - d1 * hcoeff3
    rcases mul_eq_zero.mp hfact with hc10 | hd12
    · refine hndisc ⟨d1 - d2, ?_⟩
      rw [hC4]
      linear_combination -(d1 + d2 + α) * hcoeff2 + (d1 + d2 + α) * c2 * hc10 + 4 * hcoeff0
    · have hd1sq : d1 ^ 2 = -embQ2 (P ^ 2) := by
        linear_combination hcoeff0 - d1 * hd12
      have hre : d1.re ^ 2 + 2 * d1.im ^ 2 = -(P ^ 2) := by
        have := congrArg QuadraticAlgebra.re hd1sq
        rw [Q2_sq_re] at this
        exact this
      have hP2 : 0 < P ^ 2 := sq_pos_of_ne_zero hP
      nlinarith [sq_nonneg d1.re, sq_nonneg d1.im]
  · exact no_deg1 B ⟨A, by rw [mul_comm]; exact hAB⟩ hB1

private def conjQ2 : Q2 ≃+* Q2 where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' x y := by ext <;> simp; ring
  map_add' x y := by ext <;> simp; ring

private lemma conjQ2_emb (q : ℚ) : conjQ2 (embQ2 q) = embQ2 q := by
  apply QuadraticAlgebra.ext
  · change q = q; rfl
  · change -(0 : ℚ) = 0; ring

private lemma conjQ2_invol (p : Q2[X]) :
    (p.map conjQ2.toRingHom).map conjQ2.toRingHom = p := by
  rw [Polynomial.map_map]
  have hid : conjQ2.toRingHom.comp conjQ2.toRingHom = RingHom.id Q2 := by
    apply RingHom.ext
    intro z
    exact conjQ2.left_inv z
  rw [hid, Polynomial.map_id]

private lemma irreducible_map_conjQ2 {p : Q2[X]} (hp : Irreducible p) :
    Irreducible (p.map conjQ2.toRingHom) := by
  rw [irreducible_iff] at hp ⊢
  refine ⟨?_, ?_⟩
  · intro hu
    apply hp.1
    rw [← conjQ2_invol p]
    exact hu.map (Polynomial.mapRingHom conjQ2.toRingHom)
  · intro a b hab
    have h0 : p = a.map conjQ2.toRingHom * b.map conjQ2.toRingHom := by
      rw [← Polynomial.map_mul, ← hab, conjQ2_invol]
    rcases hp.2 h0 with ha | hb
    · left
      rw [← conjQ2_invol a]
      exact ha.map (Polynomial.mapRingHom conjQ2.toRingHom)
    · right
      rw [← conjQ2_invol b]
      exact hb.map (Polynomial.mapRingHom conjQ2.toRingHom)

private lemma galois_descent_Q2 {FQ : ℚ[X]} {Hp Hm : Q2[X]}
    (hdegFQ : FQ.natDegree = 8)
    (hFK : FQ.map embQ2 = Hp * Hm)
    (hHm_eq : Hp.map conjQ2.toRingHom = Hm)
    (hHp_irr : Irreducible Hp)
    (hnot_assoc : ¬ Associated Hp Hm) :
    Irreducible FQ := by
  have hHp_prime : Prime Hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hHp_irr
  have hHm_irr : Irreducible Hm := hHm_eq ▸ irreducible_map_conjQ2 hHp_irr
  have hHm_prime : Prime Hm := UniqueFactorizationMonoid.irreducible_iff_prime.mp hHm_irr
  have hnot_unit : ¬ IsUnit FQ := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff]
  refine ⟨hnot_unit, ?_⟩
  intro f g hfg
  by_contra hneither
  push Not at hneither
  obtain ⟨hfnu, hgnu⟩ := hneither
  have hFQ0 : FQ ≠ 0 := by intro h0; rw [h0] at hdegFQ; simp at hdegFQ
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfg; exact hFQ0 hfg
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfg; exact hFQ0 hfg
  have hfd : 1 ≤ f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hd0] at hfnu hf0
    exact hfnu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hf0)))
  have hgd : 1 ≤ g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hd0] at hgnu hg0
    exact hgnu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hg0)))
  have hsumd : f.natDegree + g.natDegree = 8 := by
    rw [← natDegree_mul hf0 hg0, ← hfg, hdegFQ]
  have dvd_imp_deg : ∀ h : ℚ[X], h ≠ 0 → Hp ∣ h.map embQ2 → 8 ≤ h.natDegree := by
    intro h hh0 hdvd
    have hcomp : conjQ2.toRingHom.comp embQ2 = embQ2 := by
      apply RingHom.ext
      intro q
      exact conjQ2_emb q
    have hconj : (h.map embQ2).map conjQ2.toRingHom = h.map embQ2 := by
      rw [Polynomial.map_map, hcomp]
    have hdvd_m : Hm ∣ h.map embQ2 := by
      rw [← hHm_eq, ← hconj]
      exact Polynomial.map_dvd conjQ2.toRingHom hdvd
    have hdvd_prod : Hp * Hm ∣ h.map embQ2 := by
      obtain ⟨k, hk⟩ := hdvd
      have hHm_k : Hm ∣ k := by
        rcases hHm_prime.dvd_or_dvd (hk ▸ hdvd_m) with hHp | hk'
        · have h1 : Hp ∣ Hm := hHm_irr.dvd_symm hHp_irr hHp
          exact absurd (associated_of_dvd_dvd h1 hHp) hnot_assoc
        · exact hk'
      obtain ⟨r, hr⟩ := hHm_k
      exact ⟨r, by rw [hk, hr]; ring⟩
    rw [← hFK] at hdvd_prod
    have hmap0 : h.map embQ2 ≠ 0 := by
      intro h0
      exact hh0 (Polynomial.map_injective embQ2 embQ2.injective (by simpa using h0))
    have hle := Polynomial.natDegree_le_of_dvd hdvd_prod hmap0
    rw [Polynomial.natDegree_map_eq_of_injective embQ2.injective,
      Polynomial.natDegree_map_eq_of_injective embQ2.injective, hdegFQ] at hle
    exact hle
  have hmap_eq : Hp * Hm = f.map embQ2 * g.map embQ2 := by
    rw [← hFK, hfg, Polynomial.map_mul]
  rcases hHp_prime.dvd_or_dvd ⟨Hm, hmap_eq.symm⟩ with hf_dvd | hg_dvd
  · have := dvd_imp_deg f hf0 hf_dvd; omega
  · have := dvd_imp_deg g hg0 hg_dvd; omega

theorem cuboid_one (a b : ℕ) (_hcop : a.Coprime b) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Irreducible (X ^ 8 + C (6 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 6
      + C ((b : ℤ) ^ 4 - 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 4) * X ^ 4
      - C (6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 2
      + C ((a : ℤ) ^ 4 * (b : ℤ) ^ 4)) := by
  set F : ℤ[X] := X ^ 8 + C (6 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 6
      + C ((b : ℤ) ^ 4 - 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 4) * X ^ 4
      - C (6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 2
      + C ((a : ℤ) ^ 4 * (b : ℤ) ^ 4)
  have hlt_nat : (C (6 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 6
      + C ((b : ℤ) ^ 4 - 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 4) * X ^ 4
      - C (6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 2
      + C ((a : ℤ) ^ 4 * (b : ℤ) ^ 4) : ℤ[X]).natDegree < (X ^ 8 : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    refine (natDegree_add_le _ _).trans_lt ?_
    refine max_lt ((natDegree_sub_le _ _).trans_lt ?_) (by rw [natDegree_C]; norm_num)
    refine max_lt ((natDegree_add_le _ _).trans_lt ?_)
      ((natDegree_C_mul_X_pow_le _ _).trans_lt (by norm_num))
    exact max_lt ((natDegree_C_mul_X_pow_le _ _).trans_lt (by norm_num))
      ((natDegree_C_mul_X_pow_le _ _).trans_lt (by norm_num))
  have hF_split : F = X ^ 8 + (C (6 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 6
      + C ((b : ℤ) ^ 4 - 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 4) * X ^ 4
      - C (6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 2
      + C ((a : ℤ) ^ 4 * (b : ℤ) ^ 4)) := by
    simp only [F]; ring
  have hmonF : F.Monic := by
    rw [hF_split]
    exact (monic_X_pow 8).add_of_left (degree_lt_degree hlt_nat)
  have hdegF : F.natDegree = 8 := by
    rw [hF_split, natDegree_add_eq_left_of_natDegree_lt hlt_nat, natDegree_X_pow]
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonF.isPrimitive]
  set FQ : ℚ[X] := F.map (Int.castRingHom ℚ)
  let D : ℚ := (a : ℚ) ^ 2 - (b : ℚ) ^ 2
  let P : ℚ := (a : ℚ) * (b : ℚ)
  have hD_ne : D ≠ 0 := by
    intro h0
    have : (a : ℚ) ^ 2 = (b : ℚ) ^ 2 := by linarith
    have : (a : ℚ) = (b : ℚ) := by nlinarith
    exact hne (by exact_mod_cast this)
  have hP_ne : P ≠ 0 := by positivity
  let α : Q2 := ⟨3 * D, 2 * D⟩
  let β : Q2 := ⟨3 * D, -2 * D⟩
  let cP : Q2 := embQ2 (P ^ 2)
  let Hp : Q2[X] := X ^ 4 + C α * X ^ 2 - C cP
  let Hm : Q2[X] := X ^ 4 + C β * X ^ 2 - C cP
  have hHp_irr : Irreducible Hp := irreducible_biquad hP_ne (not_isSquare_disc ha hb hne)
  have hHm_eq : Hp.map conjQ2.toRingHom = Hm := by
    have hαβ : conjQ2 α = β := by ext <;> simp [α, β, conjQ2]
    have hcP : conjQ2 cP = cP := conjQ2_emb (P ^ 2)
    simp only [Hp, Hm, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C]
    change X ^ 4 + C (conjQ2 α) * X ^ 2 - C (conjQ2 cP) = X ^ 4 + C β * X ^ 2 - C cP
    rw [hαβ, hcP]
  have hFK : FQ.map embQ2 = Hp * Hm := by
    have hc6 : ((6 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) : ℚ) = 6 * D := by push_cast [D]; ring
    have hc4 : (((b : ℤ) ^ 4 - 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 4 : ℤ) : ℚ) =
        D ^ 2 - 2 * P ^ 2 := by push_cast [D, P]; ring
    have hc2 : ((6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) : ℚ) =
        6 * D * P ^ 2 := by push_cast [D, P]; ring
    have hc0 : (((a : ℤ) ^ 4 * (b : ℤ) ^ 4 : ℤ) : ℚ) = P ^ 4 := by push_cast [P]; ring
    have hFQ_eq : FQ = X ^ 8 + C (6 * D) * X ^ 6 + C (D ^ 2 - 2 * P ^ 2) * X ^ 4
        - C (6 * D * P ^ 2) * X ^ 2 + C (P ^ 4) := by
      simp only [FQ, F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom]
      rw [hc6, hc4, hc2, hc0]
    rw [hFQ_eq]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C]
    have hαβ_add : α + β = embQ2 (6 * D) := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, embQ2_re, α, β]; ring
      · simp only [QuadraticAlgebra.im_add, embQ2_im, α, β]; ring
    have hαβ_mul : α * β = embQ2 (D ^ 2) := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, embQ2_re, α, β]; ring
      · simp only [QuadraticAlgebra.im_mul, embQ2_im, α, β]; ring
    have hq4 : α * β - 2 * cP = embQ2 (D ^ 2 - 2 * P ^ 2) := by
      rw [hαβ_mul]; dsimp only [cP]; rw [map_sub, map_mul, map_ofNat]
    have hq2 : (α + β) * cP = embQ2 (6 * D * P ^ 2) := by
      rw [hαβ_add]; dsimp only [cP]; rw [← map_mul]
    have hq0 : cP ^ 2 = embQ2 (P ^ 4) := by
      dsimp only [cP]; rw [← map_pow]; congr 1; ring
    have hexp : Hp * Hm = X ^ 8 + C (α + β) * X ^ 6 + C (α * β - 2 * cP) * X ^ 4
        - C ((α + β) * cP) * X ^ 2 + C (cP ^ 2) := by
      dsimp only [Hp, Hm]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hexp, hq4, hq2, hq0, hαβ_add]
  have hdegFQ : FQ.natDegree = 8 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdegF]
  have hnot_assoc : ¬ Associated Hp Hm := by
    rintro ⟨u, hu⟩
    have hu_deg : (u : Q2[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
    have hu_eq : (u : Q2[X]) = C ((u : Q2[X]).coeff 0) := eq_C_of_natDegree_eq_zero hu_deg
    have h4 := congrArg (fun p => p.coeff 4) hu
    rw [hu_eq] at h4
    simp only [Hp, Hm, coeff_mul_C, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at h4
    have hu1 : (u : Q2[X]).coeff 0 = 1 := by simpa using h4
    have h2 := congrArg (fun p => p.coeff 2) hu
    rw [hu_eq, hu1, map_one, mul_one] at h2
    simp only [Hp, Hm, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at h2
    have hαβ : α = β := by simpa using h2
    have him := congrArg QuadraticAlgebra.im hαβ
    simp only [α, β] at him
    apply hD_ne
    linarith
  exact galois_descent_Q2 hdegFQ hFK hHm_eq hHp_irr hnot_assoc

end OMA.P_mo_141744_R3_H1

theorem OMA.solution : OMA.R_mo_141744_R3.H1 :=
  OMA.P_mo_141744_R3_H1.cuboid_one
