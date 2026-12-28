import OMAReductions.R_oeis_a138004_R1_H2_R1
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
Proof of oeis-a138004.R1.H2.R1.H1:
For p <= 300 with odd primes p < q sharing the same odd multiplicative order r = ord_2(p) = ord_2(q),
nontrivialCycleLengths p = {m} and nontrivialCycleLengths q = {m} cannot coexist with
nontrivialCycleLengths (p * q) = {m}.

Method:
1. Pin (p, r) with p <= 300 and odd r = ord_2(p) to 19 pairs via computable modular exponentiation.
2. Factor 2^r - 1 using q > p and q not dividing 2^d - 1 for 0 < d < r; 6 pairs are vacuous,
   and the remaining 13 pairs yield exactly 20 prime candidates q, certified prime by Lucas-Pratt.
3. Certify every (p, r, q) triple via Kronecker-encoded GF(2)[X] / (X^r + g(X)) polynomial arithmetic
   mapped to periodic binary Ducci vectors, producing contradicting divisibility m | e and not (m | e).
-/

namespace OMA.P_oeis_a138004_R1_H2_R1_H1

open Finset Polynomial OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1

/-! ### Part 1: Modular exponentiation and Lucas-Pratt primality -/

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | n + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux n a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 1 then (sq * (a % m)) % m else sq

def powMod (a e m : ℕ) : ℕ :=
  powModAux 200 a e m

lemma powModAux_eq : ∀ n a e m : ℕ, e < 2 ^ n → powModAux n a e m = a ^ e % m
  | 0, a, e, m, he => by
      have he0 : e = 0 := by simp at he; omega
      subst he0; simp [powModAux]
  | n + 1, a, e, m, he => by
      unfold powModAux
      split_ifs with h0 hodd
      · subst h0; simp
      · have hlt : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        rw [powModAux_eq n a (e / 2) m hlt]
        have heq : e = (e / 2) * 2 + 1 := by omega
        conv_rhs => rw [heq, pow_add, pow_mul, pow_one, sq]
        simp [Nat.mul_mod]
      · have hlt : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        rw [powModAux_eq n a (e / 2) m hlt]
        have heq : e = (e / 2) * 2 := by omega
        conv_rhs => rw [heq, pow_mul, sq]
        simp [Nat.mul_mod]

lemma powMod_eq {a e m : ℕ} (he : e < 2 ^ 200) : powMod a e m = a ^ e % m :=
  powModAux_eq 200 a e m he

lemma lucas_pratt {n a : ℕ} (hn : 2 ≤ n) (hn_lt : n < 2 ^ 200) (hpow : powMod a (n - 1) n = 1)
    (hfac : ∀ q : ℕ, Nat.Prime q → q ∣ n - 1 → powMod a ((n - 1) / q) n ≠ 1) :
    Nat.Prime n := by
  haveI : NeZero n := ⟨by omega⟩
  have hpow' : a ^ (n - 1) % n = 1 % n := by
    rw [← powMod_eq (by omega), hpow, Nat.mod_eq_of_lt (by omega)]
  have ha_pow : (a : ZMod n) ^ (n - 1) = 1 := by
    have hcast : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow'
    simpa using hcast
  have hcop : Nat.Coprime a n := by
    have h1 : Nat.gcd a n ∣ a ^ (n - 1) :=
      dvd_trans (Nat.gcd_dvd_left a n) (dvd_pow_self a (by omega))
    have h2 : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have h3 : Nat.gcd a n ∣ a ^ (n - 1) % n := (Nat.dvd_mod_iff h2).mpr h1
    rw [hpow', Nat.mod_eq_of_lt (by omega)] at h3
    exact Nat.eq_one_of_dvd_one h3
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : u ^ (n - 1) = 1 := by
    ext
    simp [u, ha_pow]
  have hord_dvd : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = n - 1 := by
    by_contra hne
    have hlt : orderOf u < n - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    rcases hord_dvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      have hpos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
      nlinarith
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd : q ∣ n - 1 := dvd_trans hq_dvd_k ⟨orderOf u, by linarith⟩
    rcases hq_dvd_k with ⟨t, rfl⟩
    have hdiv : (n - 1) / q = orderOf u * t := by
      rw [hk, show orderOf u * (q * t) = q * (orderOf u * t) by ring]
      exact Nat.mul_div_right _ hq_prime.pos
    have hu_div : u ^ ((n - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have ha_div : (a : ZMod n) ^ ((n - 1) / q) = 1 := by
      have := congrArg Units.val hu_div
      simpa [u] using this
    have hmod : a ^ ((n - 1) / q) % n = 1 % n := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using ha_div
    have hdiv_lt : (n - 1) / q < 2 ^ 200 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [Nat.mod_eq_of_lt (show 1 < n by omega), ← powMod_eq hdiv_lt] at hmod
    exact hfac q hq_prime hq_dvd hmod
  have htot_ge : n - 1 ≤ Nat.totient n := by
    rw [← hord_eq]
    have h1 : orderOf u ∣ Fintype.card (ZMod n)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient] at h1
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) h1
  have htot_le : Nat.totient n ≤ n - 1 := by
    have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
    omega
  exact (Nat.totient_eq_iff_prime (by omega)).mp (le_antisymm htot_le htot_ge)

lemma prime_dvd_mul_iff_or {q a b : ℕ} (hq : Nat.Prime q) (h : q ∣ a * b) :
    q ∣ a ∨ q ∣ b :=
  hq.dvd_mul.mp h

lemma eq_of_prime_dvd_prime {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r) (h : q ∣ r) :
    q = r :=
  (hr.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one

/-! ### Part 2: Lucas-Pratt primality certificates -/
set_option maxRecDepth 100000 in
private lemma prime_109 : Nat.Prime 109 := by
  apply lucas_pratt (a := 6) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 109 - 1 = 2 * 2 * 3 * 3 * 3 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
          subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_131 : Nat.Prime 131 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 131 - 1 = 2 * 5 * 13 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 13 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_167 : Nat.Prime 167 := by
  apply lucas_pratt (a := 5) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 167 - 1 = 2 * 83 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
    subst hqe; decide
  · have hqe : q = 83 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_173 : Nat.Prime 173 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 173 - 1 = 2 * 2 * 43 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 43 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_191 : Nat.Prime 191 := by
  apply lucas_pratt (a := 19) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 191 - 1 = 2 * 5 * 19 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 19 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_263 : Nat.Prime 263 := by
  apply lucas_pratt (a := 5) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 263 - 1 = 2 * 131 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
    subst hqe; decide
  · have hqe : q = 131 := eq_of_prime_dvd_prime hq prime_131 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_379 : Nat.Prime 379 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 379 - 1 = 2 * 3 * 3 * 3 * 7 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
          subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_383 : Nat.Prime 383 := by
  apply lucas_pratt (a := 5) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 383 - 1 = 2 * 191 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
    subst hqe; decide
  · have hqe : q = 191 := eq_of_prime_dvd_prime hq prime_191 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_389 : Nat.Prime 389 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 389 - 1 = 2 * 2 * 97 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 97 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_439 : Nat.Prime 439 := by
  apply lucas_pratt (a := 15) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 439 - 1 = 2 * 3 * 73 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 73 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_757 : Nat.Prime 757 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 757 - 1 = 2 * 2 * 3 * 3 * 3 * 7 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_877 : Nat.Prime 877 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 877 - 1 = 2 * 2 * 3 * 73 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
        subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 73 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_1039 : Nat.Prime 1039 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 1039 - 1 = 2 * 3 * 173 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 173 := eq_of_prime_dvd_prime hq prime_173 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_1103 : Nat.Prime 1103 := by
  apply lucas_pratt (a := 5) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 1103 - 1 = 2 * 19 * 29 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 19 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 29 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_1289 : Nat.Prime 1289 := by
  apply lucas_pratt (a := 6) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 1289 - 1 = 2 * 2 * 2 * 7 * 23 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
          subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 23 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_1451 : Nat.Prime 1451 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 1451 - 1 = 2 * 5 * 5 * 29 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
        subst hqe; decide
      · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 29 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_1579 : Nat.Prime 1579 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 1579 - 1 = 2 * 3 * 263 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 263 := eq_of_prime_dvd_prime hq prime_263 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_1777 : Nat.Prime 1777 := by
  apply lucas_pratt (a := 5) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 1777 - 1 = 2 * 2 * 2 * 2 * 3 * 37 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 37 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_2089 : Nat.Prime 2089 := by
  apply lucas_pratt (a := 7) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 2089 - 1 = 2 * 2 * 2 * 3 * 3 * 29 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 29 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_2143 : Nat.Prime 2143 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 2143 - 1 = 2 * 3 * 3 * 7 * 17 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
          subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 17 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_2531 : Nat.Prime 2531 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 2531 - 1 = 2 * 5 * 11 * 23 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
        subst hqe; decide
      · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 11 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 23 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_4049 : Nat.Prime 4049 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 4049 - 1 = 2 * 2 * 2 * 2 * 11 * 23 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 11 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 23 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_4481 : Nat.Prime 4481 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 4481 - 1 = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 5 * 7 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                ·
                  have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                  subst hqe; decide
                · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                  subst hqe; decide
              · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_5077 : Nat.Prime 5077 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 5077 - 1 = 2 * 2 * 3 * 3 * 3 * 47 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 47 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_6709 : Nat.Prime 6709 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 6709 - 1 = 2 * 2 * 3 * 13 * 43 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
          subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 13 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 43 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_7109 : Nat.Prime 7109 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 7109 - 1 = 2 * 2 * 1777 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 1777 := eq_of_prime_dvd_prime hq prime_1777 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_8963 : Nat.Prime 8963 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 8963 - 1 = 2 * 4481 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
    subst hqe; decide
  · have hqe : q = 4481 := eq_of_prime_dvd_prime hq prime_4481 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_11119 : Nat.Prime 11119 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 11119 - 1 = 2 * 3 * 17 * 109 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
        subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 17 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 109 := eq_of_prime_dvd_prime hq prime_109 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_11329 : Nat.Prime 11329 := by
  apply lucas_pratt (a := 7) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 11329 - 1 = 2 * 2 * 2 * 2 * 2 * 2 * 3 * 59 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                subst hqe; decide
              · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 59 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_12329 : Nat.Prime 12329 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 12329 - 1 = 2 * 2 * 2 * 23 * 67 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
          subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 23 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 67 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_19457 : Nat.Prime 19457 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 19457 - 1 = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 19 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                ·
                  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                  ·
                    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                    ·
                      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                      subst hqe; decide
                    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                      subst hqe; decide
                  · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                    subst hqe; decide
                · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                  subst hqe; decide
              · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 19 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_20231 : Nat.Prime 20231 := by
  apply lucas_pratt (a := 29) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 20231 - 1 = 2 * 5 * 7 * 17 * 17 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
          subst hqe; decide
        · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 17 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 17 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_45317 : Nat.Prime 45317 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 45317 - 1 = 2 * 2 * 11329 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 11329 := eq_of_prime_dvd_prime hq prime_11329 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_102103 : Nat.Prime 102103 := by
  apply lucas_pratt (a := 5) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 102103 - 1 = 2 * 3 * 7 * 11 * 13 * 17 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 11 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 13 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 17 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_121369 : Nat.Prime 121369 := by
  apply lucas_pratt (a := 7) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 121369 - 1 = 2 * 2 * 2 * 3 * 13 * 389 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 13 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 389 := eq_of_prime_dvd_prime hq prime_389 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_122921 : Nat.Prime 122921 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 122921 - 1 = 2 * 2 * 2 * 5 * 7 * 439 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 439 := eq_of_prime_dvd_prime hq prime_439 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_153649 : Nat.Prime 153649 := by
  apply lucas_pratt (a := 7) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 153649 - 1 = 2 * 2 * 2 * 2 * 3 * 3 * 11 * 97 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                subst hqe; decide
              · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 11 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 97 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_178481 : Nat.Prime 178481 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 178481 - 1 = 2 * 2 * 2 * 2 * 5 * 23 * 97 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
              subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 23 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 97 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_220553 : Nat.Prime 220553 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 220553 - 1 = 2 * 2 * 2 * 19 * 1451 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
          subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 19 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 1451 := eq_of_prime_dvd_prime hq prime_1451 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_227489 : Nat.Prime 227489 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 227489 - 1 = 2 * 2 * 2 * 2 * 2 * 7109 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 7109 := eq_of_prime_dvd_prime hq prime_7109 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_348031 : Nat.Prime 348031 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 348031 - 1 = 2 * 3 * 3 * 3 * 5 * 1289 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 1289 := eq_of_prime_dvd_prime hq prime_1289 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_1238789 : Nat.Prime 1238789 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 1238789 - 1 = 2 * 2 * 61 * 5077 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
        subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 61 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 5077 := eq_of_prime_dvd_prime hq prime_5077 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_2216897 : Nat.Prime 2216897 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 2216897 - 1 = 2 * 2 * 2 * 2 * 2 * 2 * 11 * 47 * 67 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                ·
                  have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                  subst hqe; decide
                · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                  subst hqe; decide
              · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 11 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 47 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 67 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_17735177 : Nat.Prime 17735177 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 17735177 - 1 = 2 * 2 * 2 * 2216897 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
        subst hqe; decide
      · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 2216897 := eq_of_prime_dvd_prime hq prime_2216897 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_19628971 : Nat.Prime 19628971 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 19628971 - 1 = 2 * 3 * 5 * 73 * 8963 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
          subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 73 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 8963 := eq_of_prime_dvd_prime hq prime_8963 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_64875199 : Nat.Prime 64875199 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 64875199 - 1 = 2 * 3 * 877 * 12329 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
        subst hqe; decide
      · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 877 := eq_of_prime_dvd_prime hq prime_877 hlast
      subst hqe; decide
  · have hqe : q = 12329 := eq_of_prime_dvd_prime hq prime_12329 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_420778751 : Nat.Prime 420778751 := by
  apply lucas_pratt (a := 7) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 420778751 - 1 = 2 * 5 * 5 * 5 * 5 * 7 * 19 * 2531 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                subst hqe; decide
              · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 19 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 2531 := eq_of_prime_dvd_prime hq prime_2531 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_616318177 : Nat.Prime 616318177 := by
  apply lucas_pratt (a := 5) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 616318177 - 1 = 2 * 2 * 2 * 2 * 2 * 3 * 37 * 167 * 1039 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                ·
                  have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                  subst hqe; decide
                · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                  subst hqe; decide
              · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 37 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 167 := eq_of_prime_dvd_prime hq prime_167 hlast
      subst hqe; decide
  · have hqe : q = 1039 := eq_of_prime_dvd_prime hq prime_1039 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_30327152671 : Nat.Prime 30327152671 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 30327152671 - 1 = 2 * 3 * 3 * 5 * 19 * 17735177 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 19 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 17735177 := eq_of_prime_dvd_prime hq prime_17735177 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_33057806959 : Nat.Prime 33057806959 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 33057806959 - 1 = 2 * 3 * 3 * 11 * 757 * 220553 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
            subst hqe; decide
          · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 11 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 757 := eq_of_prime_dvd_prime hq prime_757 hlast
      subst hqe; decide
  · have hqe : q = 220553 := eq_of_prime_dvd_prime hq prime_220553 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_62983048367 : Nat.Prime 62983048367 := by
  apply lucas_pratt (a := 5) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 62983048367 - 1 = 2 * 7 * 7 * 17 * 29 * 67 * 19457 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
              subst hqe; decide
            · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 17 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 29 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 67 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 19457 := eq_of_prime_dvd_prime hq prime_19457 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_131105292137 : Nat.Prime 131105292137 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 131105292137 - 1 = 2 * 2 * 2 * 7 * 13 * 17 * 1579 * 6709 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                subst hqe; decide
              · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 13 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 17 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 1579 := eq_of_prime_dvd_prime hq prime_1579 hlast
      subst hqe; decide
  · have hqe : q = 6709 := eq_of_prime_dvd_prime hq prime_6709 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_2812085643403 : Nat.Prime 2812085643403 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 2812085643403 - 1 = 2 * 3 * 3 * 3 * 7 * 379 * 19628971 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
              subst hqe; decide
            · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 379 := eq_of_prime_dvd_prime hq prime_379 hlast
      subst hqe; decide
  · have hqe : q = 19628971 := eq_of_prime_dvd_prime hq prime_19628971 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_11248342573613 : Nat.Prime 11248342573613 := by
  apply lucas_pratt (a := 2) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 11248342573613 - 1 = 2 * 2 * 2812085643403 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
      subst hqe; decide
    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
      subst hqe; decide
  · have hqe : q = 2812085643403 := eq_of_prime_dvd_prime hq prime_2812085643403 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_49971617830801 : Nat.Prime 49971617830801 := by
  apply lucas_pratt (a := 11) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 49971617830801 - 1 = 2 * 2 * 2 * 2 * 3 * 3 * 3 * 5 * 5 * 45317 * 102103 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                ·
                  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                  ·
                    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                    ·
                      have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                      subst hqe; decide
                    · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                      subst hqe; decide
                  · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                    subst hqe; decide
                · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                  subst hqe; decide
              · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 45317 := eq_of_prime_dvd_prime hq prime_45317 hlast
      subst hqe; decide
  · have hqe : q = 102103 := eq_of_prime_dvd_prime hq prime_102103 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_114282372716711 : Nat.Prime 114282372716711 := by
  apply lucas_pratt (a := 11) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 114282372716711 - 1 = 2 * 5 * 11 * 23 * 29 * 41 * 167 * 227489 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                subst hqe; decide
              · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 11 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 23 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 29 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 41 := eq_of_prime_dvd_prime hq (by decide) hlast
        subst hqe; decide
    · have hqe : q = 167 := eq_of_prime_dvd_prime hq prime_167 hlast
      subst hqe; decide
  · have hqe : q = 227489 := eq_of_prime_dvd_prime hq prime_227489 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_57912614113275649087721 : Nat.Prime 57912614113275649087721 := by
  apply lucas_pratt (a := 6) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 57912614113275649087721 - 1 = 2 * 2 * 2 * 5 * 83 * 383 * 4049 * 11248342573613 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                subst hqe; decide
              · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 5 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 83 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 383 := eq_of_prime_dvd_prime hq prime_383 hlast
        subst hqe; decide
    · have hqe : q = 4049 := eq_of_prime_dvd_prime hq prime_4049 hlast
      subst hqe; decide
  · have hqe : q = 11248342573613 := eq_of_prime_dvd_prime hq prime_11248342573613 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_4114641232003272535381657 : Nat.Prime 4114641232003272535381657 := by
  apply lucas_pratt (a := 10) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 4114641232003272535381657 - 1 = 2 * 2 * 2 * 3 * 7 * 173 * 1238789 * 114282372716711 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
                subst hqe; decide
              · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
                subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 3 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 7 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 173 := eq_of_prime_dvd_prime hq prime_173 hlast
        subst hqe; decide
    · have hqe : q = 1238789 := eq_of_prime_dvd_prime hq prime_1238789 hlast
      subst hqe; decide
  · have hqe : q = 114282372716711 := eq_of_prime_dvd_prime hq prime_114282372716711 hlast
    subst hqe; decide

set_option maxRecDepth 100000 in
private lemma prime_10350794431055162386718619237468234569 : Nat.Prime 10350794431055162386718619237468234569 := by
  apply lucas_pratt (a := 3) (by norm_num) (by norm_num) (by decide)
  intro q hq hqdvd
  have hfac : 10350794431055162386718619237468234569 - 1 = 2 * 2 * 2 * 37 * 131 * 64875199 * 4114641232003272535381657 := by norm_num
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hqdvd
              subst hqe; decide
            · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
              subst hqe; decide
          · have hqe : q = 2 := eq_of_prime_dvd_prime hq (by decide) hlast
            subst hqe; decide
        · have hqe : q = 37 := eq_of_prime_dvd_prime hq (by decide) hlast
          subst hqe; decide
      · have hqe : q = 131 := eq_of_prime_dvd_prime hq prime_131 hlast
        subst hqe; decide
    · have hqe : q = 64875199 := eq_of_prime_dvd_prime hq prime_64875199 hlast
      subst hqe; decide
  · have hqe : q = 4114641232003272535381657 := eq_of_prime_dvd_prime hq prime_4114641232003272535381657 hlast
    subst hqe; decide

/-! ### Part 3: Kronecker GF(2)[X] / (X^r + g(X)) polynomial arithmetic and Ducci bridge -/

def B : ℕ := 65536

lemma B_pos : 0 < B := by decide
lemma B_gt_one : 1 < B := by decide

def digit (x k : ℕ) : ℕ := (x / B ^ k) % B

def coeff (x k : ℕ) : ZMod 2 := ((digit x k : ℕ) : ZMod 2)

def mod2Digits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (x % 2) + B * mod2Digits n (x / B)

def checkBin : ℕ → ℕ → Bool
  | 0, x => x == 0
  | n + 1, x => (x % B ≤ 1) && checkBin n (x / B)

def sumDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % B + sumDigits n (x / B)

def kMul (r Br G a b : ℕ) : ℕ :=
  let p := a * b
  let p1 := (p % Br) + (p / Br) * G
  let p2 := (p1 % Br) + (p1 / Br) * G
  mod2Digits r p2

def kPowAux (r Br G : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, base, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then kMul r Br G acc base else acc
      kPowAux r Br G n (kMul r Br G base base) (e / 2) acc'

def kPow (r Br G a e : ℕ) : ℕ :=
  kPowAux r Br G 140 a e 1

noncomputable def toPolyN (n x : ℕ) : Polynomial (ZMod 2) :=
  ∑ k ∈ Finset.range n, Polynomial.C (coeff x k) * Polynomial.X ^ k

lemma digit_zero_eq (x : ℕ) : digit x 0 = x % B := by
  simp [digit]

lemma digit_succ_eq (x k : ℕ) : digit x (k + 1) = digit (x / B) k := by
  simp [digit, pow_succ', Nat.div_div_eq_div_mul]

lemma digit_eq_zero_of_lt {n x k : ℕ} (hx : x < B ^ n) (hk : n ≤ k) : digit x k = 0 := by
  unfold digit
  have hle : B ^ n ≤ B ^ k := Nat.pow_le_pow_right B_pos hk
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle), Nat.zero_mod]

lemma digit_lt_B (x k : ℕ) : digit x k < B :=
  Nat.mod_lt _ B_pos

lemma nat_eq_sum_digits : ∀ n x : ℕ, x < B ^ n →
    x = ∑ k ∈ Finset.range n, digit x k * B ^ k
  | 0, x, hx => by
      simp at hx
      simp [hx]
  | n + 1, x, hx => by
      have hdiv_lt : x / B < B ^ n := by
        rw [Nat.div_lt_iff_lt_mul B_pos]
        simpa [pow_succ] using hx
      have ih := nat_eq_sum_digits n (x / B) hdiv_lt
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, digit_zero_eq, digit_succ_eq]
      have hpow : ∀ k, digit (x / B) k * B ^ (k + 1) = B * (digit (x / B) k * B ^ k) := by
        intro k; rw [pow_succ']; ring
      simp_rw [hpow, ← Finset.mul_sum, ← ih]
      linarith [Nat.div_add_mod x B]

lemma digit_sum_eq : ∀ n (f : ℕ → ℕ), (∀ k < n, f k < B) →
    (∑ k ∈ Finset.range n, f k * B ^ k) < B ^ n ∧
    ∀ k < n, digit (∑ j ∈ Finset.range n, f j * B ^ j) k = f k
  | 0, f, _ => by simp
  | n + 1, f, hf => by
      have hsub := digit_sum_eq n (fun k => f (k + 1)) (fun k hk => hf (k + 1) (by omega))
      have hsum : ∑ j ∈ Finset.range (n + 1), f j * B ^ j =
          f 0 + B * ∑ j ∈ Finset.range n, f (j + 1) * B ^ j := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_one, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']; ring
      rw [hsum]
      have hf0 : f 0 < B := hf 0 (by omega)
      refine ⟨?_, ?_⟩
      · have h1 := hsub.1
        rw [pow_succ']
        nlinarith
      · intro k hk
        cases k with
        | zero =>
          rw [digit_zero_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
        | succ k =>
          rw [digit_succ_eq]
          have hdiv : (f 0 + B * ∑ j ∈ Finset.range n, f (j + 1) * B ^ j) / B =
              ∑ j ∈ Finset.range n, f (j + 1) * B ^ j := by
            rw [Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hf0, zero_add]
          rw [hdiv]
          exact hsub.2 k (by omega)

lemma checkBin_spec : ∀ n x : ℕ, checkBin n x = true →
    x < B ^ n ∧ ∀ k, digit x k ≤ 1
  | 0, x, h => by
      simp [checkBin] at h
      subst h
      exact ⟨by simp, fun k => by simp [digit]⟩
  | n + 1, x, h => by
      simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, hrest⟩
      rcases checkBin_spec n (x / B) hrest with ⟨hlt, hdig⟩
      refine ⟨?_, ?_⟩
      · rw [pow_succ']
        have hdm := Nat.div_add_mod x B
        have hmod : x % B < B := Nat.mod_lt x B_pos
        nlinarith
      · intro k
        cases k with
        | zero => simpa [digit_zero_eq] using h0
        | succ k => rw [digit_succ_eq]; exact hdig k

lemma sumDigits_eq : ∀ n x : ℕ,
    sumDigits n x = ∑ k ∈ Finset.range n, digit x k
  | 0, _ => by simp [sumDigits]
  | n + 1, x => by
      rw [sumDigits, Finset.sum_range_succ', digit_zero_eq, sumDigits_eq n (x / B)]
      simp only [digit_succ_eq]
      omega

lemma mod2Digits_spec : ∀ n x : ℕ,
    mod2Digits n x < B ^ n ∧
    ∀ k, digit (mod2Digits n x) k = if k < n then digit x k % 2 else 0
  | 0, x => by
      simp [mod2Digits, digit]
  | n + 1, x => by
      rcases mod2Digits_spec n (x / B) with ⟨hlt, hdig⟩
      have hmod2 : x % 2 < B := lt_of_lt_of_le (Nat.mod_lt x (by decide)) (by decide)
      refine ⟨?_, ?_⟩
      · rw [mod2Digits, pow_succ']
        nlinarith
      · intro k
        cases k with
        | zero =>
          simp only [mod2Digits, digit_zero_eq, Nat.zero_lt_succ, ↓reduceIte]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod2]
          have h2B : 2 ∣ B := by decide
          exact (Nat.mod_mod_of_dvd x h2B).symm
        | succ k =>
          rw [mod2Digits, digit_succ_eq]
          have hdiv : (x % 2 + B * mod2Digits n (x / B)) / B = mod2Digits n (x / B) := by
            rw [Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hmod2, zero_add]
          rw [hdiv, hdig k]
          simp [digit_succ_eq]

lemma coeff_eq_mod2 (x k : ℕ) : coeff x k = (((digit x k % 2 : ℕ) : ZMod 2)) := by
  unfold coeff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simp [Nat.ModEq])

lemma coeff_mod2Digits {n x k : ℕ} (hk : k < n) :
    coeff (mod2Digits n x) k = coeff x k := by
  rw [coeff_eq_mod2, (mod2Digits_spec n x).2 k, if_pos hk, Nat.mod_mod, ← coeff_eq_mod2]

lemma toPolyN_mod2Digits (n x : ℕ) : toPolyN n (mod2Digits n x) = toPolyN n x := by
  unfold toPolyN
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_mod2Digits (Finset.mem_range.mp hk)]

lemma toPolyN_coeff (n x k : ℕ) :
    (toPolyN n x).coeff k = if k < n then coeff x k else 0 := by
  unfold toPolyN
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hne : k ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    simp [hne]

lemma toPolyN_eq_of_lt {n m x : ℕ} (hnm : n ≤ m) (hx : x < B ^ n) :
    toPolyN m x = toPolyN n x := by
  ext k
  rw [toPolyN_coeff, toPolyN_coeff]
  split_ifs with h1 h2
  · rfl
  · have h0 : digit x k = 0 := digit_eq_zero_of_lt hx (by omega)
    simp [coeff, h0]
  · omega
  · rfl

lemma toPolyN_one {n : ℕ} (hn : 0 < n) : toPolyN n 1 = 1 := by
  ext k
  rw [toPolyN_coeff, Polynomial.coeff_one]
  cases k with
  | zero =>
    simp [hn, coeff, digit, B]
  | succ k =>
    have h0 : digit 1 (k + 1) = 0 := by
      apply digit_eq_zero_of_lt (n := 1) (by decide) (by omega)
    simp [coeff, h0]

lemma digit_mod_Bpow (p r k : ℕ) :
    digit (p % B ^ r) k = if k < r then digit p k else 0 := by
  split_ifs with hk
  · unfold digit
    have hB : B ^ r = B ^ (r - k) * B ^ k := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
    have hdvd : B ∣ B ^ (r - k) := by
      cases h : r - k with
      | zero => omega
      | succ t => rw [pow_succ']; exact dvd_mul_right B _
    have h1 : p % B ^ r / B ^ k = (p / B ^ k) % B ^ (r - k) := by
      conv_lhs => rw [hB]
      rw [Nat.mod_mul_left_div_self]
    rw [h1, Nat.mod_mod_of_dvd _ hdvd]
  · exact digit_eq_zero_of_lt (Nat.mod_lt p (pow_pos B_pos r)) (by omega)

lemma digit_div_Bpow (p r k : ℕ) :
    digit (p / B ^ r) k = digit p (k + r) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm]

lemma toPolyN_split {r n p : ℕ} (hr : r ≤ n) :
    toPolyN n p = toPolyN r (p % B ^ r) + Polynomial.X ^ r * toPolyN (n - r) (p / B ^ r) := by
  ext k
  rw [Polynomial.coeff_add, toPolyN_coeff, toPolyN_coeff, Polynomial.coeff_X_pow_mul']
  by_cases hkr : k < r
  · rw [if_pos (lt_of_lt_of_le hkr hr), if_pos hkr, if_neg (show ¬ r ≤ k by omega), add_zero]
    have hdig := digit_mod_Bpow p r k
    rw [if_pos hkr] at hdig
    simp [coeff, hdig]
  · rw [if_neg hkr, if_pos (show r ≤ k by omega), zero_add, toPolyN_coeff]
    by_cases hkn : k < n
    · rw [if_pos hkn, if_pos (show k - r < n - r by omega)]
      have hdig := digit_div_Bpow p r (k - r)
      rw [Nat.sub_add_cancel (by omega)] at hdig
      simp [coeff, hdig]
    · rw [if_neg hkn, if_neg (show ¬ k - r < n - r by omega)]

lemma carryfree_add {n x y : ℕ} (hx : x < B ^ n) (hy : y < B ^ n)
    (hbound : ∀ k < n, digit x k + digit y k < B) :
    x + y < B ^ n ∧
    (∀ k < n, digit (x + y) k = digit x k + digit y k) ∧
    toPolyN n (x + y) = toPolyN n x + toPolyN n y := by
  have hsum : x + y = ∑ k ∈ Finset.range n, (digit x k + digit y k) * B ^ k := by
    conv_lhs => rw [nat_eq_sum_digits n x hx, nat_eq_sum_digits n y hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hds := digit_sum_eq n (fun k => digit x k + digit y k) hbound
  rw [← hsum] at hds
  refine ⟨hds.1, hds.2, ?_⟩
  ext k
  rw [Polynomial.coeff_add, toPolyN_coeff, toPolyN_coeff, toPolyN_coeff]
  split_ifs with hk
  · simp [coeff, hds.2 k hk]
  · simp

lemma carryfree_mul {n m x y : ℕ} (hx : x < B ^ n) (hy : y < B ^ m)
    (hbound : ∀ k < n + m, (∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) < B) :
    x * y < B ^ (n + m) ∧
    (∀ k < n + m, digit (x * y) k = ∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) ∧
    toPolyN (n + m) (x * y) = toPolyN n x * toPolyN m y := by
  have hsum : x * y =
      ∑ k ∈ Finset.range (n + m),
        (∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) * B ^ k := by
    conv_lhs => rw [nat_eq_sum_digits n x hx, nat_eq_sum_digits m y hy]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hzero : ∀ i j, ¬ (i < n ∧ j < m) → digit x i * digit y j = 0 := by
      intro i j hnot
      by_cases hi : i < n
      · have hj : m ≤ j := by omega
        rw [digit_eq_zero_of_lt hy hj, mul_zero]
      · rw [digit_eq_zero_of_lt hx (by omega), zero_mul]
    calc
      ∑ p ∈ Finset.range n ×ˢ Finset.range m, (digit x p.1 * B ^ p.1) * (digit y p.2 * B ^ p.2)
          = ∑ p ∈ Finset.range n ×ˢ Finset.range m, (digit x p.1 * digit y p.2) * B ^ (p.1 + p.2) := by
              refine Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
      _ = ∑ k ∈ Finset.range (n + m),
            ∑ p ∈ (Finset.range n ×ˢ Finset.range m).filter (fun p => p.1 + p.2 = k),
              (digit x p.1 * digit y p.2) * B ^ k := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
              · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
                rw [(Finset.mem_filter.mp hp).2]
              · intro p hp
                rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                exact Finset.mem_range.mpr (by linarith [Finset.mem_range.mp h1, Finset.mem_range.mp h2])
      _ = ∑ k ∈ Finset.range (n + m),
            (∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) * B ^ k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.sum_mul]
              symm
              refine Finset.sum_bij_ne_zero (fun i _ _ => (i, k - i)) ?_ ?_ ?_ ?_
              · intro i hi hne
                have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hprod : digit x i * digit y (k - i) ≠ 0 := fun h0 => by simp [h0] at hne
                have hnm : i < n ∧ k - i < m := by
                  by_contra hnot
                  exact hprod (hzero i (k - i) hnot)
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr hnm.1, Finset.mem_range.mpr hnm.2⟩, by omega⟩
              · intro i1 _ _ i2 _ _ heq
                exact (Prod.mk.inj heq).1
              · intro p hp hne
                rcases Finset.mem_filter.mp hp with ⟨_, hadd⟩
                refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
                · simpa [show k - p.1 = p.2 by omega] using hne
                · ext <;> simp; omega
              · intro i hi _
                rfl
  have hds := digit_sum_eq (n + m)
    (fun k => ∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) hbound
  rw [← hsum] at hds
  refine ⟨hds.1, hds.2, ?_⟩
  ext k
  rw [toPolyN_coeff, Polynomial.coeff_mul]
  split_ifs with hk
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (toPolyN n x).coeff i * (toPolyN m y).coeff j)]
    simp only [coeff, hds.2 k hk, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [toPolyN_coeff, toPolyN_coeff]
    have h1 : (if i < n then coeff x i else 0) = ((digit x i : ℕ) : ZMod 2) := by
      split_ifs with h
      · rfl
      · rw [digit_eq_zero_of_lt hx (by omega)]; simp
    have h2 : (if k - i < m then coeff y (k - i) else 0) = ((digit y (k - i) : ℕ) : ZMod 2) := by
      split_ifs with h
      · rfl
      · rw [digit_eq_zero_of_lt hy (by omega)]; simp
    rw [h1, h2]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hadd := Finset.mem_antidiagonal.mp hp
    rw [toPolyN_coeff, toPolyN_coeff]
    by_cases h1 : p.1 < n
    · rw [if_pos h1, if_neg (by omega), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma sum_digit_reflect_le {d G : ℕ} (hG_lt : G < B ^ d) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ sumDigits d G := by
  have hrefl : ∑ i ∈ Finset.range (k + 1), digit G (k - i) =
      ∑ j ∈ Finset.range (k + 1), digit G j := by
    have h := Finset.sum_range_reflect (digit G) (k + 1)
    simpa [Nat.add_sub_cancel] using h
  rw [hrefl, sumDigits_eq]
  calc
    ∑ j ∈ Finset.range (k + 1), digit G j
        ≤ ∑ j ∈ Finset.range (max (k + 1) d), digit G j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
    _ = ∑ j ∈ Finset.range d, digit G j := by
          symm
          refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_
          exact digit_eq_zero_of_lt hG_lt (by simp at hj; omega)

lemma kMul_sound {r d G a b : ℕ} (hr : r ≤ 150) (hd : 2 * d < r) (hd0 : 0 < d)
    (hG : checkBin d G = true) (hGsum : sumDigits d G ≤ 5)
    (ha : checkBin r a = true) (hb : checkBin r b = true) :
    checkBin r (kMul r (B ^ r) G a b) = true ∧
    (Polynomial.X ^ r + toPolyN d G) ∣
      toPolyN r (kMul r (B ^ r) G a b) - toPolyN r a * toPolyN r b := by
  rcases checkBin_spec d G hG with ⟨hG_lt, hG_dig⟩
  rcases checkBin_spec r a ha with ⟨ha_lt, ha_dig⟩
  rcases checkBin_spec r b hb with ⟨hb_lt, hb_dig⟩
  set F : Polynomial (ZMod 2) := Polynomial.X ^ r + toPolyN d G
  have hXr_dvd : F ∣ Polynomial.X ^ r - toPolyN d G := by
    have hsub : Polynomial.X ^ r - toPolyN d G = F := by
      ext k
      simp only [F, Polynomial.coeff_sub, Polynomial.coeff_add]
      have := zmod2_add_self ((toPolyN d G).coeff k)
      have hneg : -(toPolyN d G).coeff k = (toPolyN d G).coeff k := by
        rw [neg_eq_iff_add_eq_zero]; exact this
      rw [sub_eq_add_neg, hneg]
    rw [hsub]
  -- Step 1: p = a * b
  have hp_bound : ∀ k < r + r, (∑ i ∈ Finset.range (k + 1), digit a i * digit b (k - i)) < B := by
    intro k hk
    have hle : ∑ i ∈ Finset.range (k + 1), digit a i * digit b (k - i) ≤ ∑ _i ∈ Finset.range (k + 1), 1 :=
      Finset.sum_le_sum fun i _ => by nlinarith [ha_dig i, hb_dig (k - i)]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    have : B = 65536 := rfl
    omega
  obtain ⟨hp_lt, hp_dig, hp_poly⟩ := carryfree_mul ha_lt hb_lt hp_bound
  set p := a * b
  have hp_dig_le : ∀ k, digit p k ≤ 300 := by
    intro k
    by_cases hk : k < r + r
    · rw [hp_dig k hk]
      have hle : ∑ i ∈ Finset.range (k + 1), digit a i * digit b (k - i) ≤ ∑ _i ∈ Finset.range (k + 1), 1 :=
        Finset.sum_le_sum fun i _ => by nlinarith [ha_dig i, hb_dig (k - i)]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
      omega
    · rw [digit_eq_zero_of_lt hp_lt (by omega)]; omega
  -- Step 2: p1 = (p % B^r) + (p / B^r) * G
  have hplo_lt : p % B ^ r < B ^ r := Nat.mod_lt p (pow_pos B_pos r)
  have hphi_lt : p / B ^ r < B ^ r := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos r), ← pow_add]
    exact hp_lt
  have hphiG_bound : ∀ k < r + d,
      (∑ i ∈ Finset.range (k + 1), digit (p / B ^ r) i * digit G (k - i)) < B := by
    intro k hk
    have hle : ∑ i ∈ Finset.range (k + 1), digit (p / B ^ r) i * digit G (k - i) ≤
        300 * ∑ i ∈ Finset.range (k + 1), digit G (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := hp_dig_le (i + r)
      rw [digit_div_Bpow]
      exact Nat.mul_le_mul_right _ this
    have hsumG : ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ 5 := le_trans (sum_digit_reflect_le hG_lt k) hGsum
    have : B = 65536 := rfl
    omega
  obtain ⟨hphiG_lt, hphiG_dig, hphiG_poly⟩ := carryfree_mul hphi_lt hG_lt hphiG_bound
  have hphiG_le : ∀ k, digit ((p / B ^ r) * G) k ≤ 1500 := by
    intro k
    by_cases hk : k < r + d
    · rw [hphiG_dig k hk]
      have hle : ∑ i ∈ Finset.range (k + 1), digit (p / B ^ r) i * digit G (k - i) ≤
          300 * ∑ i ∈ Finset.range (k + 1), digit G (k - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [digit_div_Bpow]
        exact Nat.mul_le_mul_right _ (hp_dig_le (i + r))
      have hsumG : ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ 5 := le_trans (sum_digit_reflect_le hG_lt k) hGsum
      omega
    · rw [digit_eq_zero_of_lt hphiG_lt (by omega)]; omega
  have hplo_lt_rd : p % B ^ r < B ^ (r + d) :=
    lt_of_lt_of_le hplo_lt (Nat.pow_le_pow_right B_pos (by omega))
  have hp1_bound : ∀ k < r + d, digit (p % B ^ r) k + digit ((p / B ^ r) * G) k < B := by
    intro k _
    have h1 : digit (p % B ^ r) k ≤ 300 := by
      rw [digit_mod_Bpow]; split_ifs <;> [exact hp_dig_le k; omega]
    have h2 := hphiG_le k
    have : B = 65536 := rfl
    omega
  obtain ⟨hp1_lt, hp1_dig, hp1_poly⟩ := carryfree_add hplo_lt_rd hphiG_lt hp1_bound
  set p1 := (p % B ^ r) + (p / B ^ r) * G
  have hp1_le : ∀ k, digit p1 k ≤ 1800 := by
    intro k
    by_cases hk : k < r + d
    · rw [hp1_dig k hk]
      have h1 : digit (p % B ^ r) k ≤ 300 := by
        rw [digit_mod_Bpow]; split_ifs <;> [exact hp_dig_le k; omega]
      linarith [hphiG_le k]
    · rw [digit_eq_zero_of_lt hp1_lt (by omega)]; omega
  -- Step 3: p2 = (p1 % B^r) + (p1 / B^r) * G
  have hp1lo_lt : p1 % B ^ r < B ^ r := Nat.mod_lt p1 (pow_pos B_pos r)
  have hp1hi_lt : p1 / B ^ r < B ^ d := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos r), ← pow_add, add_comm]
    exact hp1_lt
  have hp1hiG_bound : ∀ k < d + d,
      (∑ i ∈ Finset.range (k + 1), digit (p1 / B ^ r) i * digit G (k - i)) < B := by
    intro k _
    have hle : ∑ i ∈ Finset.range (k + 1), digit (p1 / B ^ r) i * digit G (k - i) ≤
        1800 * ∑ i ∈ Finset.range (k + 1), digit G (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [digit_div_Bpow]
      exact Nat.mul_le_mul_right _ (hp1_le (i + r))
    have hsumG : ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ 5 := le_trans (sum_digit_reflect_le hG_lt k) hGsum
    have : B = 65536 := rfl
    omega
  obtain ⟨hp1hiG_lt, hp1hiG_dig, hp1hiG_poly⟩ := carryfree_mul hp1hi_lt hG_lt hp1hiG_bound
  have hp1hiG_le : ∀ k, digit ((p1 / B ^ r) * G) k ≤ 9000 := by
    intro k
    by_cases hk : k < d + d
    · rw [hp1hiG_dig k hk]
      have hle : ∑ i ∈ Finset.range (k + 1), digit (p1 / B ^ r) i * digit G (k - i) ≤
          1800 * ∑ i ∈ Finset.range (k + 1), digit G (k - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [digit_div_Bpow]
        exact Nat.mul_le_mul_right _ (hp1_le (i + r))
      have hsumG : ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ 5 := le_trans (sum_digit_reflect_le hG_lt k) hGsum
      omega
    · rw [digit_eq_zero_of_lt hp1hiG_lt (by omega)]; omega
  have hp1hiG_lt_r : (p1 / B ^ r) * G < B ^ r :=
    lt_of_lt_of_le hp1hiG_lt (Nat.pow_le_pow_right B_pos (by omega))
  have hp2_bound : ∀ k < r, digit (p1 % B ^ r) k + digit ((p1 / B ^ r) * G) k < B := by
    intro k hk
    have h1 : digit (p1 % B ^ r) k ≤ 1800 := by
      rw [digit_mod_Bpow, if_pos hk]; exact hp1_le k
    have h2 := hp1hiG_le k
    have : B = 65536 := rfl
    omega
  obtain ⟨hp2_lt, _, hp2_poly⟩ := carryfree_add hp1lo_lt hp1hiG_lt_r hp2_bound
  set p2 := (p1 % B ^ r) + (p1 / B ^ r) * G
  have hcheck : ∀ n x, checkBin n (mod2Digits n x) = true := by
    intro n
    induction n with
    | zero => intro x; simp [checkBin, mod2Digits]
    | succ n ih =>
      intro x
      simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq]
      have hmod2 : x % 2 < B := lt_of_lt_of_le (Nat.mod_lt x (by decide)) (by decide)
      refine ⟨?_, ?_⟩
      · rw [mod2Digits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod2]
        omega
      · rw [mod2Digits, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hmod2, zero_add]
        exact ih (x / B)
  refine ⟨hcheck r p2, ?_⟩
  -- Congruence chain mod F
  have h1 : toPolyN (r + d) p1 - toPolyN (r + r) p =
      -(Polynomial.X ^ r - toPolyN d G) * toPolyN r (p / B ^ r) := by
    rw [hp1_poly, toPolyN_eq_of_lt (by omega : r ≤ r + d) hplo_lt, hphiG_poly]
    have hsp := toPolyN_split (r := r) (n := r + r) (p := p) (by omega)
    rw [Nat.add_sub_cancel] at hsp
    rw [hsp]; ring
  have hdvd1 : F ∣ toPolyN (r + d) p1 - toPolyN (r + r) p := by
    rw [h1]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hXr_dvd) _
  have h2 : toPolyN r p2 - toPolyN (r + d) p1 =
      -(Polynomial.X ^ r - toPolyN d G) * toPolyN d (p1 / B ^ r) := by
    rw [hp2_poly, toPolyN_eq_of_lt (by omega : d + d ≤ r) hp1hiG_lt, hp1hiG_poly]
    have hsp := toPolyN_split (r := r) (n := r + d) (p := p1) (by omega)
    rw [Nat.add_sub_cancel_left] at hsp
    rw [hsp]; ring
  have hdvd2 : F ∣ toPolyN r p2 - toPolyN (r + d) p1 := by
    rw [h2]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hXr_dvd) _
  have htot : toPolyN r (kMul r (B ^ r) G a b) - toPolyN r a * toPolyN r b =
      (toPolyN r p2 - toPolyN (r + d) p1) + (toPolyN (r + d) p1 - toPolyN (r + r) p) := by
    change toPolyN r (mod2Digits r p2) - toPolyN r a * toPolyN r b = _
    rw [toPolyN_mod2Digits, hp_poly]; ring
  rw [htot]
  exact dvd_add hdvd2 hdvd1

lemma kPowAux_sound {r d G : ℕ} (hr : r ≤ 150) (hd : 2 * d < r) (hd0 : 0 < d)
    (hG : checkBin d G = true) (hGsum : sumDigits d G ≤ 5) :
    ∀ n base e acc : ℕ, e < 2 ^ n →
      checkBin r base = true → checkBin r acc = true →
      checkBin r (kPowAux r (B ^ r) G n base e acc) = true ∧
      (Polynomial.X ^ r + toPolyN d G) ∣
        toPolyN r (kPowAux r (B ^ r) G n base e acc) - toPolyN r acc * (toPolyN r base) ^ e
  | 0, base, e, acc, he, _, hacc => by
      have he0 : e = 0 := by simp at he; omega
      subst he0
      simp [kPowAux, hacc]
  | n + 1, base, e, acc, he, hbase, hacc => by
      unfold kPowAux
      split_ifs with he0 hodd
      · subst he0
        simp [hacc]
      · obtain ⟨hacc'_bin, hacc'_dvd⟩ := kMul_sound hr hd hd0 hG hGsum hacc hbase
        obtain ⟨hsq_bin, hsq_dvd⟩ := kMul_sound hr hd hd0 hG hGsum hbase hbase
        have he_half : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        obtain ⟨hres_bin, hres_dvd⟩ :=
          kPowAux_sound hr hd hd0 hG hGsum n (kMul r (B ^ r) G base base) (e / 2)
            (kMul r (B ^ r) G acc base) he_half hsq_bin hacc'_bin
        refine ⟨hres_bin, ?_⟩
        set F := Polynomial.X ^ r + toPolyN d G
        set R := toPolyN r (kPowAux r (B ^ r) G n (kMul r (B ^ r) G base base) (e / 2)
            (kMul r (B ^ r) G acc base))
        set A := toPolyN r acc
        set U := toPolyN r base
        set A' := toPolyN r (kMul r (B ^ r) G acc base)
        set U2 := toPolyN r (kMul r (B ^ r) G base base)
        have hpow_dvd : F ∣ U2 ^ (e / 2) - (U * U) ^ (e / 2) :=
          dvd_trans hsq_dvd (sub_dvd_pow_sub_pow U2 (U * U) (e / 2))
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        have hU_pow : U ^ e = (U * U) ^ (e / 2) * U := by
          conv_lhs => rw [he_eq, pow_add, pow_mul, pow_one, sq]
        have hdecomp : R - A * U ^ e =
            (R - A' * U2 ^ (e / 2)) +
            A' * (U2 ^ (e / 2) - (U * U) ^ (e / 2)) +
            (A' - A * U) * (U * U) ^ (e / 2) := by
          rw [hU_pow]; ring
        rw [hdecomp]
        exact dvd_add (dvd_add hres_dvd (dvd_mul_of_dvd_right hpow_dvd A'))
          (dvd_mul_of_dvd_left hacc'_dvd _)
      · obtain ⟨hsq_bin, hsq_dvd⟩ := kMul_sound hr hd hd0 hG hGsum hbase hbase
        have he_half : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        obtain ⟨hres_bin, hres_dvd⟩ :=
          kPowAux_sound hr hd hd0 hG hGsum n (kMul r (B ^ r) G base base) (e / 2)
            acc he_half hsq_bin hacc
        refine ⟨hres_bin, ?_⟩
        set F := Polynomial.X ^ r + toPolyN d G
        set R := toPolyN r (kPowAux r (B ^ r) G n (kMul r (B ^ r) G base base) (e / 2) acc)
        set A := toPolyN r acc
        set U := toPolyN r base
        set U2 := toPolyN r (kMul r (B ^ r) G base base)
        have hpow_dvd : F ∣ U2 ^ (e / 2) - (U * U) ^ (e / 2) :=
          dvd_trans hsq_dvd (sub_dvd_pow_sub_pow U2 (U * U) (e / 2))
        have he_eq : e = 2 * (e / 2) := by omega
        have hU_pow : U ^ e = (U * U) ^ (e / 2) := by
          conv_lhs => rw [he_eq, pow_mul, sq]
        have hdecomp : R - A * U ^ e =
            (R - A * U2 ^ (e / 2)) + A * (U2 ^ (e / 2) - (U * U) ^ (e / 2)) := by
          rw [hU_pow]; ring
        rw [hdecomp]
        exact dvd_add hres_dvd (dvd_mul_of_dvd_right hpow_dvd A)

lemma checkBin_one {r : ℕ} (hr : 0 < r) : checkBin r 1 = true := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by decide, ?_⟩
    have hdiv : 1 / B = 0 := by decide
    rw [hdiv]
    clear hr
    induction r with
    | zero => simp [checkBin]
    | succ r ih => simp [checkBin, ih]

lemma kPow_sound {r d G a e : ℕ} (hr : r ≤ 150) (hd : 2 * d < r) (hd0 : 0 < d)
    (he_lt : e < 2 ^ 140)
    (hG : checkBin d G = true) (hGsum : sumDigits d G ≤ 5) (ha : checkBin r a = true) :
    checkBin r (kPow r (B ^ r) G a e) = true ∧
    (Polynomial.X ^ r + toPolyN d G) ∣
      toPolyN r (kPow r (B ^ r) G a e) - (toPolyN r a) ^ e := by
  have hrpos : 0 < r := by omega
  obtain ⟨hb, hdvd⟩ := kPowAux_sound hr hd hd0 hG hGsum 140 a e 1
    he_lt ha (checkBin_one hrpos)
  rw [toPolyN_one hrpos, one_mul] at hdvd
  exact ⟨hb, hdvd⟩

lemma toPolyN_add_one {r a : ℕ} (hr : 0 < r) (ha : checkBin r a = true) :
    checkBin r (mod2Digits r (a + 1)) = true ∧
    toPolyN r (mod2Digits r (a + 1)) = 1 + toPolyN r a := by
  rcases checkBin_spec r a ha with ⟨ha_lt, ha_dig⟩
  have h1_lt : 1 < B ^ r := one_lt_pow₀ B_gt_one (by omega)
  have hbound : ∀ k < r, digit a k + digit 1 k < B := by
    intro k _
    have h1 : digit a k ≤ 1 := ha_dig k
    have h2 : digit 1 k ≤ 1 := by
      cases k with
      | zero => simp [digit, B]
      | succ k => rw [digit_eq_zero_of_lt (n := 1) (by decide) (by omega)]; omega
    have : B = 65536 := rfl
    omega
  obtain ⟨_, _, hadd⟩ := carryfree_add ha_lt h1_lt hbound
  have hcheck : ∀ n x, checkBin n (mod2Digits n x) = true := by
    intro n
    induction n with
    | zero => intro x; simp [checkBin, mod2Digits]
    | succ n ih =>
      intro x
      simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq]
      have hmod2 : x % 2 < B := lt_of_lt_of_le (Nat.mod_lt x (by decide)) (by decide)
      refine ⟨?_, ?_⟩
      · rw [mod2Digits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod2]; omega
      · rw [mod2Digits, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hmod2, zero_add]; exact ih (x / B)
  refine ⟨hcheck r (a + 1), ?_⟩
  rw [toPolyN_mod2Digits, hadd, toPolyN_one hr, add_comm]

/-! ### Part 4: Polynomial-to-Ducci bridge -/

lemma toPolyN_degree_lt (n x : ℕ) : (toPolyN n x).degree < n :=
  (Polynomial.degree_lt_iff_coeff_zero (toPolyN n x) n).mpr fun k hk => by
    rw [toPolyN_coeff, if_neg (by omega)]

lemma F_monic {r d G : ℕ} (hdr : d < r) :
    (Polynomial.X ^ r + toPolyN d G).Monic ∧
    (Polynomial.X ^ r + toPolyN d G).natDegree = r := by
  have hdeg : (toPolyN d G).degree < (Polynomial.X ^ r : Polynomial (ZMod 2)).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_trans (toPolyN_degree_lt d G) (WithBot.coe_lt_coe.mpr hdr)
  have hmon : (Polynomial.X ^ r + toPolyN d G).Monic :=
    (Polynomial.monic_X_pow r).add_of_left hdeg
  have hnd : (Polynomial.X ^ r + toPolyN d G).natDegree = r := by
    have hdeq : (Polynomial.X ^ r + toPolyN d G).degree = (r : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeq
  exact ⟨hmon, hnd⟩

lemma modByMonic_eq_of_dvd {F P Q : Polynomial (ZMod 2)} (hF : F.Monic) (hdvd : F ∣ P - Q) :
    P %ₘ F = Q %ₘ F := by
  rcases hdvd with ⟨C, hC⟩
  have hP : P = Q + F * C := by linear_combination hC
  rw [hP, Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hF).mpr (dvd_mul_right F C), add_zero]

lemma pow_mod_dvd {F A : Polynomial (ZMod 2)} {N : ℕ} (_hN : 0 < N) (hAN : F ∣ A ^ N - 1) (k : ℕ) :
    F ∣ A ^ k - A ^ (k % N) := by
  have hdm : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
  have hpow : A ^ k = (A ^ N) ^ (k / N) * A ^ (k % N) := by
    conv_lhs => rw [hdm, pow_add, pow_mul]
  rw [hpow]
  have h1 : (A ^ N) ^ (k / N) * A ^ (k % N) - A ^ (k % N) =
      ((A ^ N) ^ (k / N) - 1 ^ (k / N)) * A ^ (k % N) := by simp [sub_mul]
  rw [h1]
  exact dvd_mul_of_dvd_left (dvd_trans hAN (sub_dvd_pow_sub_pow (A ^ N) 1 (k / N))) _

lemma ducci_poly_iterate {F A : Polynomial (ZMod 2)} {N b : ℕ} (hF : F.Monic)
    (hN : 0 < N) (hAN : F ∣ A ^ N - 1) :
    ∀ t : ℕ, ∀ i : Fin N,
      ducci^[t] (fun j : Fin N => (A ^ j.val %ₘ F).coeff b) i =
      (((1 + A) ^ t * A ^ i.val) %ₘ F).coeff b
  | 0, i => by simp
  | t + 1, i => by
      rw [Function.iterate_succ_apply', ducci]
      rw [ducci_poly_iterate hF hN hAN t i, ducci_poly_iterate hF hN hAN t (finRotate N i)]
      rw [finRotate_val hN]
      have hstep : F ∣ (1 + A) ^ t * A ^ ((i.val + 1) % N) - (1 + A) ^ t * A ^ (i.val + 1) := by
        have h1 := pow_mod_dvd hN hAN (i.val + 1)
        have h2 : (1 + A) ^ t * A ^ ((i.val + 1) % N) - (1 + A) ^ t * A ^ (i.val + 1) =
            -(1 + A) ^ t * (A ^ (i.val + 1) - A ^ ((i.val + 1) % N)) := by ring
        rw [h2]
        exact dvd_mul_of_dvd_right h1 _
      rw [modByMonic_eq_of_dvd hF hstep, ← Polynomial.coeff_add, ← Polynomial.add_modByMonic]
      congr 2
      ring

lemma contradiction_of_kronecker_witness
    {r d G p N m e alpha gamma b_u b_l : ℕ}
    (hr : r ≤ 150) (hd : 2 * d < r) (hd0 : 0 < d)
    (hp_odd : Odd p) (hN_odd : Odd N) (he_pos : 0 < e)
    (hp_lt : p < 2 ^ 140) (hN_lt : N < 2 ^ 140) (he_lt : e < 2 ^ 140)
    (hp_unif : nontrivialCycleLengths p = {m})
    (hN_unif : nontrivialCycleLengths N = {m})
    (hG : checkBin d G = true) (hGsum : sumDigits d G ≤ 5)
    (ha : checkBin r alpha = true) (hg : checkBin r gamma = true)
    (hbu : b_u < r) (hbl : b_l < r)
    (ha_pow : kPow r (B ^ r) G alpha p = 1)
    (hg_pow : kPow r (B ^ r) G gamma N = 1)
    (hg1_pow : kPow r (B ^ r) G (mod2Digits r (gamma + 1)) e = 1)
    (hu_nz : digit (mod2Digits r (gamma + 1)) b_u % 2 = 1)
    (hl_neq : digit (kMul r (B ^ r) G
        (kPow r (B ^ r) G (mod2Digits r (alpha + 1)) e)
        (mod2Digits r (alpha + 1))) b_l % 2 ≠
      digit (mod2Digits r (alpha + 1)) b_l % 2) :
    False := by
  have hrpos : 0 < r := by omega
  have hdr : d < r := by omega
  have hp_pos : 0 < p := by rcases hp_odd with ⟨k, rfl⟩; omega
  have hN_pos : 0 < N := by rcases hN_odd with ⟨k, rfl⟩; omega
  set F : Polynomial (ZMod 2) := Polynomial.X ^ r + toPolyN d G
  obtain ⟨hF_monic, hF_deg⟩ := F_monic (G := G) hdr
  have hF_degree : F.degree = (r : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hF_monic.ne_zero, hF_deg]
  have hmod_toPolyN : ∀ x : ℕ, toPolyN r x %ₘ F = toPolyN r x := fun x =>
    Polynomial.modByMonic_eq_self_iff hF_monic |>.mpr (by rw [hF_degree]; exact toPolyN_degree_lt r x)
  -- Upper bound: m | e from gamma on Fin N
  obtain ⟨hg1_bin, hg1_poly⟩ := toPolyN_add_one hrpos hg
  obtain ⟨_, hg_dvd⟩ := kPow_sound hr hd hd0 hN_lt hG hGsum hg (e := N)
  rw [hg_pow, toPolyN_one hrpos] at hg_dvd
  have hGN_dvd : F ∣ (toPolyN r gamma) ^ N - 1 := by
    simpa [dvd_neg] using dvd_neg.mpr hg_dvd
  obtain ⟨_, hg1e_dvd⟩ := kPow_sound hr hd hd0 he_lt hG hGsum hg1_bin (e := e)
  rw [hg1_pow, toPolyN_one hrpos, hg1_poly] at hg1e_dvd
  have hG1e_dvd : F ∣ (1 + toPolyN r gamma) ^ e - 1 := by
    simpa [dvd_neg] using dvd_neg.mpr hg1e_dvd
  let vN : Fin N → ZMod 2 := fun j => ((toPolyN r gamma) ^ j.val %ₘ F).coeff b_u
  let u : Fin N → ZMod 2 := ducci vN
  have hu_per : u ∈ Function.periodicPts ducci :=
    mem_periodicPts_of_sum_eq_zero hN_odd (sum_ducci vN)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, hN_pos⟩
    have h1 : u ⟨0, hN_pos⟩ = (((1 + toPolyN r gamma) ^ 1 * (toPolyN r gamma) ^ 0) %ₘ F).coeff b_u :=
      ducci_poly_iterate hF_monic hN_pos hGN_dvd 1 ⟨0, hN_pos⟩
    rw [hval, pow_one, pow_zero, mul_one, ← hg1_poly, hmod_toPolyN, toPolyN_coeff, if_pos hbu,
      coeff_eq_mod2, hu_nz] at h1
    exact (by decide : (0 : ZMod 2) ≠ (1 : ZMod 2)) h1
  have hu_fix : ducci^[e] u = u := by
    ext i
    change ducci^[e + 1] vN i = ducci^[1] vN i
    rw [ducci_poly_iterate hF_monic hN_pos hGN_dvd (e + 1) i,
        ducci_poly_iterate hF_monic hN_pos hGN_dvd 1 i]
    congr 1
    apply modByMonic_eq_of_dvd hF_monic
    have hdiff : (1 + toPolyN r gamma) ^ (e + 1) * (toPolyN r gamma) ^ i.val -
        (1 + toPolyN r gamma) ^ 1 * (toPolyN r gamma) ^ i.val =
        ((1 + toPolyN r gamma) ^ e - 1) * ((1 + toPolyN r gamma) * (toPolyN r gamma) ^ i.val) := by ring
    rw [hdiff]
    exact dvd_mul_of_dvd_left hG1e_dvd _
  have hm_eq_u : Function.minimalPeriod ducci u = m :=
    minimalPeriod_eq_of_uniform hN_unif hu_ne hu_per
  have hm_dvd_e : m ∣ e := by
    rw [← hm_eq_u]
    exact Function.IsPeriodicPt.minimalPeriod_dvd hu_fix
  -- Lower bound: not (m | e) from alpha on Fin p
  obtain ⟨ha1_bin, ha1_poly⟩ := toPolyN_add_one hrpos ha
  obtain ⟨_, ha_dvd⟩ := kPow_sound hr hd hd0 hp_lt hG hGsum ha (e := p)
  rw [ha_pow, toPolyN_one hrpos] at ha_dvd
  have hAp_dvd : F ∣ (toPolyN r alpha) ^ p - 1 := by
    simpa [dvd_neg] using dvd_neg.mpr ha_dvd
  obtain ⟨ha1e_bin, ha1e_dvd⟩ := kPow_sound hr hd hd0 he_lt hG hGsum ha1_bin (e := e)
  obtain ⟨_, hmul_dvd⟩ := kMul_sound hr hd hd0 hG hGsum ha1e_bin ha1_bin
  set A1 := toPolyN r (mod2Digits r (alpha + 1))
  set A1e := toPolyN r (kPow r (B ^ r) G (mod2Digits r (alpha + 1)) e)
  set A1e1 := toPolyN r (kMul r (B ^ r) G (kPow r (B ^ r) G (mod2Digits r (alpha + 1)) e)
      (mod2Digits r (alpha + 1)))
  have hA1e1_dvd : F ∣ A1e1 - (1 + toPolyN r alpha) ^ (e + 1) := by
    have hdiff : A1e1 - (1 + toPolyN r alpha) ^ (e + 1) =
        (A1e1 - A1e * A1) + (A1e - A1 ^ e) * A1 := by
      rw [ha1_poly]; ring
    rw [hdiff]
    exact dvd_add hmul_dvd (dvd_mul_of_dvd_left ha1e_dvd A1)
  let vp : Fin p → ZMod 2 := fun j => ((toPolyN r alpha) ^ j.val %ₘ F).coeff b_l
  let w : Fin p → ZMod 2 := ducci vp
  have hw_per : w ∈ Function.periodicPts ducci :=
    mem_periodicPts_of_sum_eq_zero hp_odd (sum_ducci vp)
  have hw_not_fix : ducci^[e] w ≠ w := by
    intro hfix
    have hval := congrFun hfix ⟨0, hp_pos⟩
    change ducci^[e + 1] vp ⟨0, hp_pos⟩ = ducci^[1] vp ⟨0, hp_pos⟩ at hval
    rw [ducci_poly_iterate hF_monic hp_pos hAp_dvd (e + 1) ⟨0, hp_pos⟩,
        ducci_poly_iterate hF_monic hp_pos hAp_dvd 1 ⟨0, hp_pos⟩] at hval
    simp only [pow_zero, mul_one, pow_one] at hval
    rw [← modByMonic_eq_of_dvd hF_monic hA1e1_dvd, hmod_toPolyN, ← ha1_poly, hmod_toPolyN] at hval
    rw [toPolyN_coeff, toPolyN_coeff, if_pos hbl, if_pos hbl, coeff_eq_mod2, coeff_eq_mod2] at hval
    have hmod_eq : digit (kMul r (B ^ r) G
        (kPow r (B ^ r) G (mod2Digits r (alpha + 1)) e)
        (mod2Digits r (alpha + 1))) b_l % 2 =
        digit (mod2Digits r (alpha + 1)) b_l % 2 := by
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ 2).mp hval
      simpa [Nat.ModEq] using hcast
    exact hl_neq hmod_eq
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0] at hw_not_fix
    exact hw_not_fix (ducci_iterate_zero e)
  have hm_eq_w : Function.minimalPeriod ducci w = m :=
    minimalPeriod_eq_of_uniform hp_unif hw_ne hw_per
  have hw_fix_m : ducci^[m] w = w := ducci_iterate_uniform_eq hp_unif hw_per
  rcases hm_dvd_e with ⟨k, rfl⟩
  have hfix_e : ducci^[m * k] w = w := by
    rw [mul_comm, Function.iterate_mul]
    exact Function.IsPeriodicPt.iterate hw_fix_m k
  exact hw_not_fix hfix_e

/-! ### Part 5: Per-triple Kronecker certificates for all 20 (p, r, q) cases -/
set_option maxRecDepth 1000000 in
private lemma case_23_11_89 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 23 = {m})
    (_hq_unif : nontrivialCycleLengths 89 = {m})
    (hpq_unif : nontrivialCycleLengths (23 * 89) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 11) (d := 3) (G := 0x100000001) (p := 23) (N := 23 * 89) (m := m)
    (e := 23) (alpha := 0x100000001000000000000000000010000) (gamma := 0x100000001000000000000000000010001)
    (b_u := 1) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨11, by norm_num⟩ ⟨1023, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hpq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_47_23_178481 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 47 = {m})
    (_hq_unif : nontrivialCycleLengths 178481 = {m})
    (hpq_unif : nontrivialCycleLengths (47 * 178481) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 23) (d := 6) (G := 0x100000000000000000001) (p := 47) (N := 47 * 178481) (m := m)
    (e := 47) (alpha := 0x10001000100010001000100000001000100000001000000010001000000010001000100010001000000010000) (gamma := 0x10001000100010001000100000001000100000001000000010001000000010001000100010001000000010001)
    (b_u := 1) (b_l := 2)
    (by decide) (by decide) (by decide)
    ⟨23, by norm_num⟩ ⟨4194303, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hpq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_71_35_122921 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 71 = {m})
    (hq_unif : nontrivialCycleLengths 122921 = {m})
    (_hpq_unif : nontrivialCycleLengths (71 * 122921) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 35) (d := 3) (G := 0x100000001) (p := 71) (N := 122921) (m := m)
    (e := 483939977) (alpha := 0x10001000100010001000100010000000000000001000100000001000100010000000000000001000100000000000000000001000100000001000000000001000100000001) (gamma := 0x10000000100010000000100000001000100000001000000010000000100010000000100010000000000000001000100010000000100010001000000010001000000010001)
    (b_u := 1) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨35, by norm_num⟩ ⟨61460, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_79_39_121369 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 79 = {m})
    (hq_unif : nontrivialCycleLengths 121369 = {m})
    (_hpq_unif : nontrivialCycleLengths (79 * 121369) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 39) (d := 5) (G := 0x10000000000000001) (p := 79) (N := 121369) (m := m)
    (e := 6958934353) (alpha := 0x100000000000100010000000100010001000000010001000000000001000000010000000100000000000000000000000100010001000100000000000000000001000000000001000000010001) (gamma := 0x100000000000100000001000100010001000000000000000000000001000000000000000100000000000100010001000000010000000100010001000000000000000100000000000000000000)
    (b_u := 0) (b_l := 2)
    (by decide) (by decide) (by decide)
    ⟨39, by norm_num⟩ ⟨60684, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_103_51_2143 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 103 = {m})
    (hq_unif : nontrivialCycleLengths 2143 = {m})
    (_hpq_unif : nontrivialCycleLengths (103 * 2143) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 51) (d := 7) (G := 0x1000000000001000000010001) (p := 103) (N := 2143) (m := m)
    (e := 321685687669321) (alpha := 0x100000000000100010000000100000001000000000000000000010001000100000001000000010001000100010000000000010000000000000000000100010000000000000000000100000001000100010001000000010001000000010001000100010000) (gamma := 0x1000000000000000100000000000100000000000000010001000000000000000000010001000100000001000000000001000100000000000000000000000000000000000100000001000100010000000100010001000000000000000100000000)
    (b_u := 0) (b_l := 1)
    (by decide) (by decide) (by decide)
    ⟨51, by norm_num⟩ ⟨1071, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_103_51_11119 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 103 = {m})
    (hq_unif : nontrivialCycleLengths 11119 = {m})
    (_hpq_unif : nontrivialCycleLengths (103 * 11119) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 51) (d := 7) (G := 0x1000000000001000000010001) (p := 103) (N := 11119) (m := m)
    (e := 321685687669321) (alpha := 0x100000000000100010000000100000001000000000000000000010001000100000001000000010001000100010000000000010000000000000000000100010000000000000000000100000001000100010001000000010001000000010001000100010000) (gamma := 0x100010001000100010001000100010001000100010001000000010000000000000001000000000001000000000000000100000000000000000000000000000000000000000000000100000001000000010001000100000001000100010000000000010001)
    (b_u := 1) (b_l := 1)
    (by decide) (by decide) (by decide)
    ⟨51, by norm_num⟩ ⟨5559, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_167_83_57912614113275649087721 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 167 = {m})
    (_hq_unif : nontrivialCycleLengths 57912614113275649087721 = {m})
    (hpq_unif : nontrivialCycleLengths (167 * 57912614113275649087721) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 83) (d := 15) (G := 0x100000000000000000000000000000000000000010000000000010001) (p := 167) (N := 167 * 57912614113275649087721) (m := m)
    (e := 167) (alpha := 0x100010001000000010001000100000000000000010001000100000001000100000001000000010000000000000000000100010001000000010000000100010001000000000001000000010000000100010000000000000001000000000000000000000000000100010000000000000001000100000000000100000000000000000001000000010000000100010000000100010000000100010001000000000001) (gamma := 0x100010001000000010001000100000000000000010001000100000001000100000001000000010000000000000000000100010001000000010000000100010001000000000001000000010000000100010000000000000001000000000000000000000000000100010000000000000001000100000000000100000000000000000001000000010000000100010000000100010000000100010001000000000000)
    (b_u := 0) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨83, by norm_num⟩ ⟨4835703278458516698824703, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hpq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_191_95_420778751 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 191 = {m})
    (hq_unif : nontrivialCycleLengths 420778751 = {m})
    (_hpq_unif : nontrivialCycleLengths (191 * 420778751) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 95) (d := 12) (G := 0x100000000000000000000000000000000000000000001) (p := 191) (N := 420778751) (m := m)
    (e := 1277873588939747380541031457) (alpha := 0x1000000010001000000000001000000010001000100000000000100000001000100000000000000000001000100000001000100010000000000000001000100010000000100010001000000000000000000000000000000000000000100000000000000010001000000010001000000000000000100000000000000010001000000010000000000000000000000000000000100000000000000000000000000000001000000010001000000000000000000000001000100010001) (gamma := 0x1000100000000000000010001000100000001000100000000000100010000000100000001000000000001000100010001000000000001000000000000000100010001000100000000000000010001000100000001000000010001000100010001000100010001000000000001000000000001000000000001000000010001000000000000000000000000000100000000000000000001000000010001000000000001000000010001000000010001000100000001000000000000)
    (b_u := 0) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨95, by norm_num⟩ ⟨210389375, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_191_95_30327152671 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 191 = {m})
    (hq_unif : nontrivialCycleLengths 30327152671 = {m})
    (_hpq_unif : nontrivialCycleLengths (191 * 30327152671) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 95) (d := 12) (G := 0x100000000000000000000000000000000000000000001) (p := 191) (N := 30327152671) (m := m)
    (e := 1277873588939747380541031457) (alpha := 0x1000000010001000000000001000000010001000100000000000100000001000100000000000000000001000100000001000100010000000000000001000100010000000100010001000000000000000000000000000000000000000100000000000000010001000000010001000000000000000100000000000000010001000000010000000000000000000000000000000100000000000000000000000000000001000000010001000000000000000000000001000100010001) (gamma := 0x100000000000100010001000000000000000000000000000100010000000000010000000000010001000000010001000100000001000000010001000100000000000100000000000000000001000000010000000000010000000000010001000100000000000100010001000100000000000000010001000100010000000000000001000100000000000100010000000000000000000000010001000000000001000000010001000000000000000100000000000000010000)
    (b_u := 0) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨95, by norm_num⟩ ⟨15163576335, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_199_99_153649 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 199 = {m})
    (hq_unif : nontrivialCycleLengths 153649 = {m})
    (_hpq_unif : nontrivialCycleLengths (199 * 153649) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 99) (d := 11) (G := 0x10000000000000000000100000000000000010001) (p := 199) (N := 153649) (m := m)
    (e := 27557621744091943510797895769) (alpha := 0x100000001000000010000000000000000000000010001000100000001000000000000000000000000000000000000000100010000000000000000000100000000000100000001000000010000000100000000000100010000000100000001000100010000000100010001000100010001000100010001000100010000000000000001000100010001000100010001000100000001000100000001000100010001000100000001000100000000000000000001000000000001000100010001000100010000) (gamma := 0x100010001000100000001000000010001000100010001000000000000000100000001000000000001000100010001000000000001000100010000000000000000000000010000000000000000000100000000000000010000000000010001000100010000000100000000000100000000000000000000000100010000000100000001000100000000000000010001000000010000000000000001000100010001000100000001000000010000000100010000000000000000000100000001000000000001)
    (b_u := 3) (b_l := 1)
    (by decide) (by decide) (by decide)
    ⟨99, by norm_num⟩ ⟨76824, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_199_99_33057806959 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 199 = {m})
    (hq_unif : nontrivialCycleLengths 33057806959 = {m})
    (_hpq_unif : nontrivialCycleLengths (199 * 33057806959) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 99) (d := 11) (G := 0x10000000000000000000100000000000000010001) (p := 199) (N := 33057806959) (m := m)
    (e := 8682538357727598640388378119) (alpha := 0x100000001000000010000000000000000000000010001000100000001000000000000000000000000000000000000000100010000000000000000000100000000000100000001000000010000000100000000000100010000000100000001000100010000000100010001000100010001000100010001000100010000000000000001000100010001000100010001000100000001000100000001000100010001000100000001000100000000000000000001000000000001000100010001000100010000) (gamma := 0x100010001000100010001000000010000000100000001000000000001000000010000000100000001000100000000000100010001000100010000000000000000000100000000000100010001000100000000000000010001000100010001000000010001000100000001000000010001000100000001000100010000000100000000000100000000000100000001000100000000000100010000000000010001000000010001000100010001000000010000000000000001000100000001000100000001)
    (b_u := 2) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨99, by norm_num⟩ ⟨16528903479, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_223_37_616318177 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 223 = {m})
    (_hq_unif : nontrivialCycleLengths 616318177 = {m})
    (hpq_unif : nontrivialCycleLengths (223 * 616318177) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 37) (d := 10) (G := 0x1000000000000000000000000000100010001) (p := 223) (N := 223 * 616318177) (m := m)
    (e := 223) (alpha := 0x1000000010000000100000000000100010000000100000000000100000000000000010001000000000000000100010000000100010000000000010001000000010001000000000000) (gamma := 0x1000000010000000100000000000100010000000100000000000100000000000000010001000000000000000100010000000100010000000000010001000000010001000000000001)
    (b_u := 3) (b_l := 1)
    (by decide) (by decide) (by decide)
    ⟨111, by norm_num⟩ ⟨68719476735, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hpq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_233_29_1103 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 233 = {m})
    (hq_unif : nontrivialCycleLengths 1103 = {m})
    (_hpq_unif : nontrivialCycleLengths (233 * 1103) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 29) (d := 3) (G := 0x100000001) (p := 233) (N := 1103) (m := m)
    (e := 2304167) (alpha := 0x1000100000001000100000001000100000001000000000001000000010001000100010000000100000001000000010001000100000001) (gamma := 0x1000100010001000000010000000000010001000000010001000000000001000100000000000100010000000000000001000000000000)
    (b_u := 0) (b_l := 2)
    (by decide) (by decide) (by decide)
    ⟨116, by norm_num⟩ ⟨551, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_233_29_2089 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 233 = {m})
    (_hq_unif : nontrivialCycleLengths 2089 = {m})
    (hpq_unif : nontrivialCycleLengths (233 * 2089) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 29) (d := 3) (G := 0x100000001) (p := 233) (N := 233 * 2089) (m := m)
    (e := 256999) (alpha := 0x1000100000001000100000001000100000001000000000001000000010001000100010000000100000001000000010001000100000001) (gamma := 0x10000000000000000000000010001000100010001000000010000000100000000000000000000000000000001000100000000000000010001)
    (b_u := 1) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨116, by norm_num⟩ ⟨243368, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hpq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_239_119_20231 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 239 = {m})
    (hq_unif : nontrivialCycleLengths 20231 = {m})
    (_hpq_unif : nontrivialCycleLengths (239 * 20231) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 119) (d := 9) (G := 0x100000000000000000000000000000001) (p := 239) (N := 20231) (m := m)
    (e := 5233181085767385326392941182206081) (alpha := 0x10000000100010001000000010001000100010000000100000000000000000000000000010001000000010001000000000001000100000000000100000001000000000001000000010000000100000000000100000000000100010000000000010001000100010000000000000000000000000001000100000000000100010000000100000000000000010001000100010001000000000001000000000000000100010001000000000001000000010000000100000000000100000000000100000000000000000001000000010000000000010000000100010000000000010001000100000001000100010000) (gamma := 0x10000000000010000000100000000000000010000000100000000000100010001000100010001000000010001000000010000000100000000000100010000000100010000000100010000000000000000000000000001000100010001000000010001000000000000000100000001000100010001000000000000000000010001000000010000000100000001000100010001000100000001000100010001000100010000000100000000000100000000000000000000000100010001000000010001000100010000000100000001000100000001000100000000000000010001000100010000000100010001)
    (b_u := 1) (b_l := 1)
    (by decide) (by decide) (by decide)
    ⟨119, by norm_num⟩ ⟨10115, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_239_119_62983048367 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 239 = {m})
    (hq_unif : nontrivialCycleLengths 62983048367 = {m})
    (_hpq_unif : nontrivialCycleLengths (239 * 62983048367) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 119) (d := 9) (G := 0x100000000000000000000000000000001) (p := 239) (N := 62983048367) (m := m)
    (e := 5233181085767385326392941182206081) (alpha := 0x10000000100010001000000010001000100010000000100000000000000000000000000010001000000010001000000000001000100000000000100000001000000000001000000010000000100000000000100000000000100010000000000010001000100010000000000000000000000000001000100000000000100010000000100000000000000010001000100010001000000000001000000000000000100010001000000000001000000010000000100000000000100000000000100000000000000000001000000010000000000010000000100010000000000010001000100000001000100010000) (gamma := 0x1000000010000000000010001000000000000000100000001000000010000000000000000000000010000000000000001000100010000000000000000000100010000000000000001000000000000000100010000000100010000000000000000000000000000000000000001000000000000000100010001000000000000000100000001000000000000000000000000000100000000000000000000000000010000000100010001000100000001000000000000000100010001000000000001000100010000000000010001000100000000000100010000000100000000000000010000000100010000)
    (b_u := 0) (b_l := 1)
    (by decide) (by decide) (by decide)
    ⟨119, by norm_num⟩ ⟨31491524183, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_239_119_131105292137 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 239 = {m})
    (hq_unif : nontrivialCycleLengths 131105292137 = {m})
    (_hpq_unif : nontrivialCycleLengths (239 * 131105292137) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 119) (d := 9) (G := 0x100000000000000000000000000000001) (p := 239) (N := 131105292137) (m := m)
    (e := 2780811706663003918208801381339633) (alpha := 0x10000000100010001000000010001000100010000000100000000000000000000000000010001000000010001000000000001000100000000000100000001000000000001000000010000000100000000000100000000000100010000000000010001000100010000000000000000000000000001000100000000000100010000000100000000000000010001000100010001000000000001000000000000000100010001000000000001000000010000000100000000000100000000000100000000000000000001000000010000000000010000000100010000000000010001000100000001000100010000) (gamma := 0x1000100000000000000010000000100010000000100000001000100010000000100010000000100000001000000010000000000000000000000000001000000000000000000000001000100010000000100000001000100010001000000000001000100010001000000010000000100010001000100010001000000010000000000010001000000000000000000010001000100000001000000000001000000010000000100000001000000000000000000000001000100000000000000000001000000010000000000000000000000000001000000000001000000000001000100010000)
    (b_u := 0) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨119, by norm_num⟩ ⟨65552646068, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_263_131_10350794431055162386718619237468234569 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 263 = {m})
    (_hq_unif : nontrivialCycleLengths 10350794431055162386718619237468234569 = {m})
    (hpq_unif : nontrivialCycleLengths (263 * 10350794431055162386718619237468234569) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 131) (d := 14) (G := 0x10000000000000000000000000000000000000000000100010001) (p := 263) (N := 263 * 10350794431055162386718619237468234569) (m := m)
    (e := 263) (alpha := 0x100000001000100010001000100000001000100010000000000010000000000010000000000000001000100010000000100010001000000010001000000000000000100010001000000000000000100010000000000010000000100000001000100000000000100010001000000000001000100000000000100010000000000010000000000000000000100000001000100000001000000000001000000000001000000000001000000000000000100000000000000000000000000010001000000010001000000010001000000000000000000010000000100000000000000000000000000000000000100000000000100000001000000000000000100000000) (gamma := 0x100000001000100010001000100000001000100010000000000010000000000010000000000000001000100010000000100010001000000010001000000000000000100010001000000000000000100010000000000010000000100000001000100000000000100010001000000000001000100000000000100010000000000010000000000000000000100000001000100000001000000000001000000000001000000000001000000000000000100000000000000000000000000010001000000010001000000010001000000000000000000010000000100000000000000000000000000000000000100000000000100000001000000000000000100000001)
    (b_u := 2) (b_l := 1)
    (by decide) (by decide) (by decide)
    ⟨131, by norm_num⟩ ⟨1361129467683753853853498429727072845823, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hpq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_271_135_348031 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 271 = {m})
    (hq_unif : nontrivialCycleLengths 348031 = {m})
    (_hpq_unif : nontrivialCycleLengths (271 * 348031) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 135) (d := 12) (G := 0x100000000000000000000000000000000000000000001) (p := 271) (N := 348031) (m := m)
    (e := 6222306137982874760473135678752333009481) (alpha := 0x10000000100010000000000010001000100010001000000000001000000000001000000000001000000000000000000010001000000010000000000000000000100000001000100000001000000010001000100000001000000000001000100010000000100010001000000000000000100010001000000000001000100010001000100000000000100000000000000000001000000000001000000000000000000000001000000000001000100010000000100000000000000000001000100000001000000010001000000010000000000000000000000000001000000010000000000010001000000000001000000000000000100010001000100010001000000000001000100010001) (gamma := 0x10000000100000000000100010000000000000000000100000001000000010000000000000000000100000000000100000001000000000000000000010001000000000000000100010000000100010000000100000001000100000000000100000000000000010001000000000001000100010000000000010001000100010000000100010000000100000000000000000001000100000000000100000000000000010001000000010000000100000000000100010001000100010001000000000000000000010000000000010001000000010000000100000001000100010000000000010000000000010001000100000001000100010001000000000001000000010001000000010001)
    (b_u := 1) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨135, by norm_num⟩ ⟨174015, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

set_option maxRecDepth 1000000 in
private lemma case_271_135_49971617830801 {m : ℕ}
    (hp_unif : nontrivialCycleLengths 271 = {m})
    (hq_unif : nontrivialCycleLengths 49971617830801 = {m})
    (_hpq_unif : nontrivialCycleLengths (271 * 49971617830801) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 135) (d := 12) (G := 0x100000000000000000000000000000000000000000001) (p := 271) (N := 49971617830801) (m := m)
    (e := 6222306137982874760473135678752333009481) (alpha := 0x10000000100010000000000010001000100010001000000000001000000000001000000000001000000000000000000010001000000010000000000000000000100000001000100000001000000010001000100000001000000000001000100010000000100010001000000000000000100010001000000000001000100010001000100000000000100000000000000000001000000000001000000000000000000000001000000000001000100010000000100000000000000000001000100000001000000010001000000010000000000000000000000000001000000010000000000010001000000000001000000000000000100010001000100010001000000000001000100010001) (gamma := 0x100010001000100000000000100010000000100010000000100010001000000000001000000010000000100000000000100010001000000010000000000010000000100000001000000000001000100000001000100000001000000000000000000000001000000010001000100000001000000000000000000010001000100010000000000010001000000000000000000000000000100010001000000010000000000000000000000000000000000000000000100010000000000000001000100000000000100000000000000010000000000000001000100010001000100010000000100000001000100010001000100010000000100010001000100010001000000000000000000000001)
    (b_u := 6) (b_l := 0)
    (by decide) (by decide) (by decide)
    ⟨135, by norm_num⟩ ⟨24985808915400, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)
    hp_unif hq_unif
    rfl (by decide) rfl rfl (by decide) (by decide)
    rfl rfl rfl rfl (by decide)

/-! ### Part 6: Classification of odd primes p <= 300 with odd ord_2(p) -/

def findOrd2Aux (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, cur, k =>
    if cur == 1 then k
    else findOrd2Aux p fuel ((cur * 2) % p) (k + 1)

def findOrd2 (p : ℕ) : ℕ :=
  if p ≤ 2 then 0 else findOrd2Aux p p (2 % p) 1

def validPR (p r : ℕ) : Bool :=
  (p == 7 && r == 3) || (p == 23 && r == 11) || (p == 31 && r == 5) ||
  (p == 47 && r == 23) || (p == 71 && r == 35) || (p == 73 && r == 9) ||
  (p == 79 && r == 39) || (p == 89 && r == 11) || (p == 103 && r == 51) ||
  (p == 127 && r == 7) || (p == 151 && r == 15) || (p == 167 && r == 83) ||
  (p == 191 && r == 95) || (p == 199 && r == 99) || (p == 223 && r == 37) ||
  (p == 233 && r == 29) || (p == 239 && r == 119) || (p == 263 && r == 131) ||
  (p == 271 && r == 135)

def checkAllP (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun p =>
    if Nat.Prime p && p % 2 == 1 then
      let r := findOrd2 p
      if r % 2 == 1 then
        powMod 2 r p == 1 && validPR p r
      else
        powMod 2 r p == 1 && r > 0 && r < p
    else true

set_option maxRecDepth 100000 in
lemma checkAllP_300 : checkAllP 300 = true := by decide

lemma findOrd2Aux_spec (p : ℕ) (hp : 2 < p) :
    ∀ fuel cur k : ℕ, cur = 2 ^ k % p →
      (∀ t, 0 < t → t < k → 2 ^ t % p ≠ 1) →
      findOrd2Aux p fuel cur k ≠ 0 →
      let r := findOrd2Aux p fuel cur k
      0 < r ∧ 2 ^ r % p = 1 ∧ (∀ t, 0 < t → t < r → 2 ^ t % p ≠ 1)
  | 0, _, _, _, _, hne => absurd rfl hne
  | fuel + 1, cur, k, hcur, hmin, hne => by
      unfold findOrd2Aux at hne ⊢
      split_ifs at hne ⊢ with h1
      · simp only [beq_iff_eq] at h1
        have hkpos : 0 < k := Nat.pos_of_ne_zero hne
        exact ⟨hkpos, hcur ▸ h1, hmin⟩
      · simp only [beq_iff_eq] at h1
        apply findOrd2Aux_spec p hp fuel ((cur * 2) % p) (k + 1)
        · rw [hcur, pow_succ, Nat.mod_mul_mod]
        · intro t htpos htlt
          by_cases htk : t < k
          · exact hmin t htpos htk
          · have hteq : t = k := by omega
            subst hteq
            rw [← hcur]
            exact h1
        · exact hne

lemma ord2_eq_findOrd2 {p r : ℕ} (hp_le : p ≤ 300) (hp : Nat.Prime p) (hp_odd : Odd p)
    (hr_odd : Odd r) (hr_pos : 0 < r)
    (hdvd : p ∣ 2 ^ r - 1) (hmin : ∀ t, 0 < t → t < r → ¬ p ∣ 2 ^ t - 1) :
    validPR p r = true := by
  have hp2 : 2 < p := by
    have := hp.two_le
    rcases hp_odd with ⟨k, rfl⟩
    omega
  have hall := List.all_eq_true.mp checkAllP_300 p (List.mem_range.mpr (by omega))
  have hp_mod2 : p % 2 = 1 := by rcases hp_odd with ⟨k, rfl⟩; omega
  simp only [hp, hp_mod2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hall
  set r0 := findOrd2 p
  have hr0_spec : 0 < r0 ∧ 2 ^ r0 % p = 1 ∧ (∀ t, 0 < t → t < r0 → 2 ^ t % p ≠ 1) := by
    have hr0_ne : r0 ≠ 0 := by
      split_ifs at hall with hodd0
      · intro h0; rw [h0] at hodd0; simp at hodd0
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
        omega
    have hne_aux : findOrd2Aux p p (2 % p) 1 ≠ 0 := by
      simpa [r0, findOrd2, show ¬ p ≤ 2 by omega] using hr0_ne
    have hsp := findOrd2Aux_spec p hp2 p (2 % p) 1 (by simp) (fun t ht1 ht2 => by omega) hne_aux
    simpa [r0, findOrd2, show ¬ p ≤ 2 by omega] using hsp
  have hdvd_iff : ∀ t, p ∣ 2 ^ t - 1 ↔ 2 ^ t % p = 1 := by
    intro t
    rw [pow_two_sub_one_dvd_iff_modEq]
    simp [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hr_eq : r = r0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hr0_spec.2.2 r hr_pos hlt ((hdvd_iff r).mp hdvd)
    · exact hmin r0 hr0_spec.1 hgt ((hdvd_iff r0).mpr hr0_spec.2.1)
  rw [hr_eq]
  have hr0_mod2 : r0 % 2 = 1 := by rcases hr_odd with ⟨k, hk⟩; omega
  simp only [hr0_mod2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hall
  exact hall.2

lemma elim_le {p q u : ℕ} (hpq : p < q) (hu_pos : 0 < u) (hu_le : u ≤ p) (h : q ∣ u) : False := by
  have := Nat.le_of_dvd hu_pos h
  omega

lemma elim_old {q r d u : ℕ} (hmin : ∀ t, 0 < t → t < r → ¬ q ∣ 2 ^ t - 1)
    (hd0 : 0 < d) (hdr : d < r) (hu : u ∣ 2 ^ d - 1) (h : q ∣ u) : False :=
  hmin d hd0 hdr (dvd_trans h hu)

/-! ### Part 7: Elimination of all 19 (p, r) pairs -/
set_option maxRecDepth 100000 in
private lemma handle_7_3 {q m : ℕ} (_hq : Nat.Prime q) (hpq : 7 < q)
    (hqdvd : q ∣ 2 ^ 3 - 1)
    (_hqmin : ∀ t, 0 < t → t < 3 → ¬ q ∣ 2 ^ t - 1)
    (_hp_unif : nontrivialCycleLengths 7 = {m})
    (_hq_unif : nontrivialCycleLengths q = {m})
    (_hpq_unif : nontrivialCycleLengths (7 * q) = {m}) : False := by
  have hfac : 2 ^ 3 - 1 = 7 := rfl
  rw [hfac] at hqdvd
  exact elim_le hpq (by decide) (by decide) hqdvd

set_option maxRecDepth 100000 in
private lemma handle_23_11 {q m : ℕ} (hq : Nat.Prime q) (hpq : 23 < q)
    (hqdvd : q ∣ 2 ^ 11 - 1)
    (_hqmin : ∀ t, 0 < t → t < 11 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 23 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (23 * q) = {m}) : False := by
  have hfac : 2 ^ 11 - 1 = 23 * 89 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    exact elim_le hpq (by decide) (by decide) hqdvd
  ·
    have hqe : q = 89 := eq_of_prime_dvd_prime hq (by decide) hlast
    subst hqe
    exact case_23_11_89 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_31_5 {q m : ℕ} (_hq : Nat.Prime q) (hpq : 31 < q)
    (hqdvd : q ∣ 2 ^ 5 - 1)
    (_hqmin : ∀ t, 0 < t → t < 5 → ¬ q ∣ 2 ^ t - 1)
    (_hp_unif : nontrivialCycleLengths 31 = {m})
    (_hq_unif : nontrivialCycleLengths q = {m})
    (_hpq_unif : nontrivialCycleLengths (31 * q) = {m}) : False := by
  have hfac : 2 ^ 5 - 1 = 31 := rfl
  rw [hfac] at hqdvd
  exact elim_le hpq (by decide) (by decide) hqdvd

set_option maxRecDepth 100000 in
private lemma handle_47_23 {q m : ℕ} (hq : Nat.Prime q) (hpq : 47 < q)
    (hqdvd : q ∣ 2 ^ 23 - 1)
    (_hqmin : ∀ t, 0 < t → t < 23 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 47 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (47 * q) = {m}) : False := by
  have hfac : 2 ^ 23 - 1 = 47 * 178481 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    exact elim_le hpq (by decide) (by decide) hqdvd
  ·
    have hqe : q = 178481 := eq_of_prime_dvd_prime hq prime_178481 hlast
    subst hqe
    exact case_47_23_178481 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_71_35 {q m : ℕ} (hq : Nat.Prime q) (hpq : 71 < q)
    (hqdvd : q ∣ 2 ^ 35 - 1)
    (hqmin : ∀ t, 0 < t → t < 35 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 71 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (71 * q) = {m}) : False := by
  have hfac : 2 ^ 35 - 1 = 31 * 127 * 71 * 122921 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        exact elim_le hpq (by decide) (by decide) hqdvd
      ·
        exact elim_old (d := 7) hqmin (by decide) (by decide) ⟨1, rfl⟩ hlast
    ·
      exact elim_le hpq (by decide) (by decide) hlast
  ·
    have hqe : q = 122921 := eq_of_prime_dvd_prime hq prime_122921 hlast
    subst hqe
    exact case_71_35_122921 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_73_9 {q m : ℕ} (hq : Nat.Prime q) (hpq : 73 < q)
    (hqdvd : q ∣ 2 ^ 9 - 1)
    (_hqmin : ∀ t, 0 < t → t < 9 → ¬ q ∣ 2 ^ t - 1)
    (_hp_unif : nontrivialCycleLengths 73 = {m})
    (_hq_unif : nontrivialCycleLengths q = {m})
    (_hpq_unif : nontrivialCycleLengths (73 * q) = {m}) : False := by
  have hfac : 2 ^ 9 - 1 = 7 * 73 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    exact elim_le hpq (by decide) (by decide) hqdvd
  ·
    exact elim_le hpq (by decide) (by decide) hlast

set_option maxRecDepth 100000 in
private lemma handle_79_39 {q m : ℕ} (hq : Nat.Prime q) (hpq : 79 < q)
    (hqdvd : q ∣ 2 ^ 39 - 1)
    (hqmin : ∀ t, 0 < t → t < 39 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 79 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (79 * q) = {m}) : False := by
  have hfac : 2 ^ 39 - 1 = 7 * 8191 * 79 * 121369 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        exact elim_le hpq (by decide) (by decide) hqdvd
      ·
        exact elim_old (d := 13) hqmin (by decide) (by decide) ⟨1, rfl⟩ hlast
    ·
      exact elim_le hpq (by decide) (by decide) hlast
  ·
    have hqe : q = 121369 := eq_of_prime_dvd_prime hq prime_121369 hlast
    subst hqe
    exact case_79_39_121369 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_89_11 {q m : ℕ} (hq : Nat.Prime q) (hpq : 89 < q)
    (hqdvd : q ∣ 2 ^ 11 - 1)
    (_hqmin : ∀ t, 0 < t → t < 11 → ¬ q ∣ 2 ^ t - 1)
    (_hp_unif : nontrivialCycleLengths 89 = {m})
    (_hq_unif : nontrivialCycleLengths q = {m})
    (_hpq_unif : nontrivialCycleLengths (89 * q) = {m}) : False := by
  have hfac : 2 ^ 11 - 1 = 23 * 89 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    exact elim_le hpq (by decide) (by decide) hqdvd
  ·
    exact elim_le hpq (by decide) (by decide) hlast

set_option maxRecDepth 100000 in
private lemma handle_103_51 {q m : ℕ} (hq : Nat.Prime q) (hpq : 103 < q)
    (hqdvd : q ∣ 2 ^ 51 - 1)
    (hqmin : ∀ t, 0 < t → t < 51 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 103 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (103 * q) = {m}) : False := by
  have hfac : 2 ^ 51 - 1 = 7 * 131071 * 103 * 2143 * 11119 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          exact elim_le hpq (by decide) (by decide) hqdvd
        ·
          exact elim_old (d := 17) hqmin (by decide) (by decide) ⟨1, rfl⟩ hlast
      ·
        exact elim_le hpq (by decide) (by decide) hlast
    ·
      have hqe : q = 2143 := eq_of_prime_dvd_prime hq prime_2143 hlast
      subst hqe
      exact case_103_51_2143 hp_unif hq_unif hpq_unif
  ·
    have hqe : q = 11119 := eq_of_prime_dvd_prime hq prime_11119 hlast
    subst hqe
    exact case_103_51_11119 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_127_7 {q m : ℕ} (_hq : Nat.Prime q) (hpq : 127 < q)
    (hqdvd : q ∣ 2 ^ 7 - 1)
    (_hqmin : ∀ t, 0 < t → t < 7 → ¬ q ∣ 2 ^ t - 1)
    (_hp_unif : nontrivialCycleLengths 127 = {m})
    (_hq_unif : nontrivialCycleLengths q = {m})
    (_hpq_unif : nontrivialCycleLengths (127 * q) = {m}) : False := by
  have hfac : 2 ^ 7 - 1 = 127 := rfl
  rw [hfac] at hqdvd
  exact elim_le hpq (by decide) (by decide) hqdvd

set_option maxRecDepth 100000 in
private lemma handle_151_15 {q m : ℕ} (hq : Nat.Prime q) (hpq : 151 < q)
    (hqdvd : q ∣ 2 ^ 15 - 1)
    (_hqmin : ∀ t, 0 < t → t < 15 → ¬ q ∣ 2 ^ t - 1)
    (_hp_unif : nontrivialCycleLengths 151 = {m})
    (_hq_unif : nontrivialCycleLengths q = {m})
    (_hpq_unif : nontrivialCycleLengths (151 * q) = {m}) : False := by
  have hfac : 2 ^ 15 - 1 = 7 * 31 * 151 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      exact elim_le hpq (by decide) (by decide) hqdvd
    ·
      exact elim_le hpq (by decide) (by decide) hlast
  ·
    exact elim_le hpq (by decide) (by decide) hlast

set_option maxRecDepth 100000 in
private lemma handle_167_83 {q m : ℕ} (hq : Nat.Prime q) (hpq : 167 < q)
    (hqdvd : q ∣ 2 ^ 83 - 1)
    (_hqmin : ∀ t, 0 < t → t < 83 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 167 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (167 * q) = {m}) : False := by
  have hfac : 2 ^ 83 - 1 = 167 * 57912614113275649087721 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    exact elim_le hpq (by decide) (by decide) hqdvd
  ·
    have hqe : q = 57912614113275649087721 := eq_of_prime_dvd_prime hq prime_57912614113275649087721 hlast
    subst hqe
    exact case_167_83_57912614113275649087721 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_191_95 {q m : ℕ} (hq : Nat.Prime q) (hpq : 191 < q)
    (hqdvd : q ∣ 2 ^ 95 - 1)
    (hqmin : ∀ t, 0 < t → t < 95 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 191 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (191 * q) = {m}) : False := by
  have hfac : 2 ^ 95 - 1 = 31 * 524287 * 191 * 420778751 * 30327152671 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          exact elim_le hpq (by decide) (by decide) hqdvd
        ·
          exact elim_old (d := 19) hqmin (by decide) (by decide) ⟨1, rfl⟩ hlast
      ·
        exact elim_le hpq (by decide) (by decide) hlast
    ·
      have hqe : q = 420778751 := eq_of_prime_dvd_prime hq prime_420778751 hlast
      subst hqe
      exact case_191_95_420778751 hp_unif hq_unif hpq_unif
  ·
    have hqe : q = 30327152671 := eq_of_prime_dvd_prime hq prime_30327152671 hlast
    subst hqe
    exact case_191_95_30327152671 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_199_99 {q m : ℕ} (hq : Nat.Prime q) (hpq : 199 < q)
    (hqdvd : q ∣ 2 ^ 99 - 1)
    (hqmin : ∀ t, 0 < t → t < 99 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 199 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (199 * q) = {m}) : False := by
  have hfac : 2 ^ 99 - 1 = 7 * 23 * 73 * 89 * 599479 * 199 * 153649 * 33057806959 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                exact elim_le hpq (by decide) (by decide) hqdvd
              ·
                exact elim_le hpq (by decide) (by decide) hlast
            ·
              exact elim_le hpq (by decide) (by decide) hlast
          ·
            exact elim_le hpq (by decide) (by decide) hlast
        ·
          exact elim_old (d := 33) hqmin (by decide) (by decide) ⟨14329, rfl⟩ hlast
      ·
        exact elim_le hpq (by decide) (by decide) hlast
    ·
      have hqe : q = 153649 := eq_of_prime_dvd_prime hq prime_153649 hlast
      subst hqe
      exact case_199_99_153649 hp_unif hq_unif hpq_unif
  ·
    have hqe : q = 33057806959 := eq_of_prime_dvd_prime hq prime_33057806959 hlast
    subst hqe
    exact case_199_99_33057806959 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_223_37 {q m : ℕ} (hq : Nat.Prime q) (hpq : 223 < q)
    (hqdvd : q ∣ 2 ^ 37 - 1)
    (_hqmin : ∀ t, 0 < t → t < 37 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 223 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (223 * q) = {m}) : False := by
  have hfac : 2 ^ 37 - 1 = 223 * 616318177 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    exact elim_le hpq (by decide) (by decide) hqdvd
  ·
    have hqe : q = 616318177 := eq_of_prime_dvd_prime hq prime_616318177 hlast
    subst hqe
    exact case_223_37_616318177 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_233_29 {q m : ℕ} (hq : Nat.Prime q) (hpq : 233 < q)
    (hqdvd : q ∣ 2 ^ 29 - 1)
    (_hqmin : ∀ t, 0 < t → t < 29 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 233 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (233 * q) = {m}) : False := by
  have hfac : 2 ^ 29 - 1 = 233 * 1103 * 2089 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      exact elim_le hpq (by decide) (by decide) hqdvd
    ·
      have hqe : q = 1103 := eq_of_prime_dvd_prime hq prime_1103 hlast
      subst hqe
      exact case_233_29_1103 hp_unif hq_unif hpq_unif
  ·
    have hqe : q = 2089 := eq_of_prime_dvd_prime hq prime_2089 hlast
    subst hqe
    exact case_233_29_2089 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_239_119 {q m : ℕ} (hq : Nat.Prime q) (hpq : 239 < q)
    (hqdvd : q ∣ 2 ^ 119 - 1)
    (hqmin : ∀ t, 0 < t → t < 119 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 239 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (239 * q) = {m}) : False := by
  have hfac : 2 ^ 119 - 1 = 127 * 131071 * 239 * 20231 * 62983048367 * 131105292137 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            exact elim_le hpq (by decide) (by decide) hqdvd
          ·
            exact elim_old (d := 17) hqmin (by decide) (by decide) ⟨1, rfl⟩ hlast
        ·
          exact elim_le hpq (by decide) (by decide) hlast
      ·
        have hqe : q = 20231 := eq_of_prime_dvd_prime hq prime_20231 hlast
        subst hqe
        exact case_239_119_20231 hp_unif hq_unif hpq_unif
    ·
      have hqe : q = 62983048367 := eq_of_prime_dvd_prime hq prime_62983048367 hlast
      subst hqe
      exact case_239_119_62983048367 hp_unif hq_unif hpq_unif
  ·
    have hqe : q = 131105292137 := eq_of_prime_dvd_prime hq prime_131105292137 hlast
    subst hqe
    exact case_239_119_131105292137 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_263_131 {q m : ℕ} (hq : Nat.Prime q) (hpq : 263 < q)
    (hqdvd : q ∣ 2 ^ 131 - 1)
    (_hqmin : ∀ t, 0 < t → t < 131 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 263 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (263 * q) = {m}) : False := by
  have hfac : 2 ^ 131 - 1 = 263 * 10350794431055162386718619237468234569 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    exact elim_le hpq (by decide) (by decide) hqdvd
  ·
    have hqe : q = 10350794431055162386718619237468234569 := eq_of_prime_dvd_prime hq prime_10350794431055162386718619237468234569 hlast
    subst hqe
    exact case_263_131_10350794431055162386718619237468234569 hp_unif hq_unif hpq_unif

set_option maxRecDepth 100000 in
private lemma handle_271_135 {q m : ℕ} (hq : Nat.Prime q) (hpq : 271 < q)
    (hqdvd : q ∣ 2 ^ 135 - 1)
    (hqmin : ∀ t, 0 < t → t < 135 → ¬ q ∣ 2 ^ t - 1)
    (hp_unif : nontrivialCycleLengths 271 = {m})
    (hq_unif : nontrivialCycleLengths q = {m})
    (hpq_unif : nontrivialCycleLengths (271 * q) = {m}) : False := by
  have hfac : 2 ^ 135 - 1 = 7 * 31 * 73 * 151 * 631 * 23311 * 262657 * 271 * 348031 * 49971617830801 := rfl
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
  ·
    rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
    ·
      rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
      ·
        rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
        ·
          rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
          ·
            rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
            ·
              rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
              ·
                rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                ·
                  rcases hq.dvd_mul.mp hqdvd with hqdvd | hlast
                  ·
                    exact elim_le hpq (by decide) (by decide) hqdvd
                  ·
                    exact elim_le hpq (by decide) (by decide) hlast
                ·
                  exact elim_le hpq (by decide) (by decide) hlast
              ·
                exact elim_le hpq (by decide) (by decide) hlast
            ·
              exact elim_old (d := 45) hqmin (by decide) (by decide) ⟨55759702201, rfl⟩ hlast
          ·
            exact elim_old (d := 45) hqmin (by decide) (by decide) ⟨1509346321, rfl⟩ hlast
        ·
          exact elim_old (d := 27) hqmin (by decide) (by decide) ⟨511, rfl⟩ hlast
      ·
        exact elim_le hpq (by decide) (by decide) hlast
    ·
      have hqe : q = 348031 := eq_of_prime_dvd_prime hq prime_348031 hlast
      subst hqe
      exact case_271_135_348031 hp_unif hq_unif hpq_unif
  ·
    have hqe : q = 49971617830801 := eq_of_prime_dvd_prime hq prime_49971617830801 hlast
    subst hqe
    exact case_271_135_49971617830801 hp_unif hq_unif hpq_unif

end OMA.P_oeis_a138004_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a138004_R1_H2_R1.H1 := by
  intro p q r m hp_le hp hq hp_odd hq_odd hpq hr_odd hr_pos hp_dvd hq_dvd hp_min hq_min
    _hm_dvd hp_unif hq_unif hpq_unif
  have hvalid := OMA.P_oeis_a138004_R1_H2_R1_H1.ord2_eq_findOrd2
    hp_le hp hp_odd hr_odd hr_pos hp_dvd hp_min
  simp only [OMA.P_oeis_a138004_R1_H2_R1_H1.validPR, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hvalid
  rcases hvalid with
    (((((((((((((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩

  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_7_3 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_23_11 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_31_5 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_47_23 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_71_35 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_73_9 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_79_39 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_89_11 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_103_51 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_127_7 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_151_15 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_167_83 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_191_95 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_199_99 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_223_37 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_233_29 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_239_119 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_263_131 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
  · exact OMA.P_oeis_a138004_R1_H2_R1_H1.handle_271_135 hq hpq hq_dvd hq_min hp_unif hq_unif hpq_unif
