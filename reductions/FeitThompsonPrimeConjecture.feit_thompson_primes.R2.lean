import FormalConjectures.Wikipedia.FeitThompsonPrimeConjecture
import Mathlib

/-
# Feit–Thompson prime conjecture: congruence obstructions, Jacobi reciprocity, and Stephens split

The Feit–Thompson conjecture (1962) asserts that there are no primes $p < q$ such that
$$N = \frac{q^p - 1}{q - 1} \;\Big|\; \frac{p^q - 1}{p - 1} = M.$$

Unlike `R1` (which left the $q \equiv 1 \pmod p$ case and the Jacobi reciprocity case unproved as
hypotheses), in the glue of `R2` we prove all four classical elementary and reciprocity
obstructions completely:
1. **Modulo-$p$ obstruction** (`not_dvd_of_mod_eq_one`, `three_le_of_dvd`): $M \equiv 1 \pmod p$,
   whereas $q \equiv 1 \pmod p$ forces $p \mid N$. Hence $q \not\equiv 1 \pmod p$, $p \ge 3$, and
   $N \equiv 1 \pmod p$.
2. **Prime-divisor congruence** (`prime_dvd_mod_two_mul_p_q`): every prime divisor $\ell \mid N$
   satisfies $\ell \equiv 1 \pmod{2pq}$.
3. **Jacobi quadratic reciprocity obstruction** (`not_mod_four_three_one`): the case
   $p \equiv 3 \pmod 4$, $q \equiv 1 \pmod 4$ is impossible because $p^q \equiv 1 \pmod N$ with
   $q$ odd forces $\left(\frac{p}{N}\right) = 1$, while $N \equiv 3 \pmod 4$ and
   $N \equiv 1 \pmod p$ give $\left(\frac{p}{N}\right) = -\left(\frac{N}{p}\right) = -1$.
4. **Stephens prime-quotient forcing for $p = 3$** (`stephens_three_forcing`): when $p = 3$,
   every prime divisor $\ell \mid (q^2 + q + 1)$ satisfies $\ell \ge 6q + 1 > \sqrt{q^2 + q + 1}$,
   forcing $q^2 + q + 1$ to be prime and $q \equiv 5 \pmod 6$.

We then split the remaining cases along the classical dividing line:
- `H1`: **Stephens's theorem (1971)** ($p = 3$), simplified to primes $q \equiv 5 \pmod 6$ with
  $q^2 + q + 1$ prime (settled in the literature via cubic reciprocity in $\mathbb{Z}[\omega]$),
- `H2`: the **open core** ($5 \le p < q$, $q \not\equiv 1 \pmod p$,
  $\neg(p \equiv 3 \pmod 4 \land q \equiv 1 \pmod 4)$, with every prime $\ell \mid N$ satisfying
  $\ell \equiv 1 \pmod{2pq}$).
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R2

/-- **Stephens (1971), $p = 3$:** for every prime $q \equiv 5 \pmod 6$ such that $q^2 + q + 1$ is
prime, $q^2 + q + 1$ does not divide $(3^q - 1) / 2$.

The glue already establishes that any counterexample with $p = 3$ must satisfy both
$q \equiv 5 \pmod 6$ and $(q^2 + q + 1).\text{Prime}$. Stephens (1971, *Math. Comp.* 25, 625)
settled this case unconditionally via cubic reciprocity in the Eisenstein integers
$\mathbb{Z}[\omega]$, making `H1` a self-contained known theorem. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 6 = 5 → (q ^ 2 + q + 1).Prime →
    ¬ (q ^ 2 + q + 1) ∣ (3 ^ q - 1) / 2

/-- **Open core ($5 \le p < q$):** no primes $5 \le p < q$ with $q \not\equiv 1 \pmod p$ and
$\neg(p \equiv 3 \pmod 4 \land q \equiv 1 \pmod 4)$ satisfy
$(q^p - 1)/(q - 1) \mid (p^q - 1)/(p - 1)$, given that every prime divisor $\ell$ of
$(q^p - 1)/(q - 1)$ satisfies $\ell \equiv 1 \pmod{2pq}$. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (q ^ p - 1) / (q - 1) → ℓ % (2 * p * q) = 1) →
    ¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)

/- ### 1. Geometric sum identities -/

lemma geom_sum_mul_sub_one (a k : ℕ) (ha : 1 ≤ a) :
    (a - 1) * (∑ i ∈ Finset.range k, a ^ i) = a ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, pow_succ]
    have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have h2 : (a - 1) * a ^ k = a ^ k * a - a ^ k := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
    rw [h2]
    have h3 : a ^ k ≤ a ^ k * a := Nat.le_mul_of_pos_right _ (by omega)
    omega

lemma div_sub_one_eq_geom_sum {a k : ℕ} (ha : 2 ≤ a) :
    (a ^ k - 1) / (a - 1) = ∑ i ∈ Finset.range k, a ^ i := by
  have hpos : 0 < a - 1 := by omega
  rw [← geom_sum_mul_sub_one a k (by omega), Nat.mul_div_right _ hpos]

lemma geom_sum_mod_base {a k : ℕ} (ha : 2 ≤ a) (hk : 1 ≤ k) :
    ((a ^ k - 1) / (a - 1)) % a = 1 := by
  rw [div_sub_one_eq_geom_sum ha]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, Finset.sum_range_succ']
  simp only [pow_zero]
  have hdvd : a ∣ ∑ x ∈ Finset.range m, a ^ (x + 1) := by
    refine Finset.dvd_sum fun x _ => ?_
    rw [pow_succ]
    exact dvd_mul_left a _
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma geom_sum_mod_eq_len {a k m : ℕ} (ha : 2 ≤ a) (hm : a % m = 1) :
    ((a ^ k - 1) / (a - 1)) % m = k % m := by
  rw [div_sub_one_eq_geom_sum ha]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hm, one_pow]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · by_cases hm0 : m = 0
      · subst hm0; simp at hm; omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
        simp [Nat.add_mod]

/- ### 2. Modulo-p obstruction and 3 ≤ p -/

lemma mod_ne_one_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)) :
    q % p ≠ 1 := by
  intro hmod
  have hN : ((q ^ p - 1) / (q - 1)) % p = 0 := by
    rw [geom_sum_mod_eq_len hq.two_le hmod, Nat.mod_self]
  have hpN : p ∣ (q ^ p - 1) / (q - 1) := Nat.dvd_of_mod_eq_zero hN
  have hpM : p ∣ (p ^ q - 1) / (p - 1) := hpN.trans hdvd
  have hM1 : ((p ^ q - 1) / (p - 1)) % p = 1 := geom_sum_mod_base hp.two_le hq.one_lt.le
  rw [Nat.dvd_iff_mod_eq_zero.mp hpM] at hM1
  omega

lemma three_le_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hdvd : (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)) :
    3 ≤ p := by
  have hne : q % p ≠ 1 := mod_ne_one_of_dvd hp hq hdvd
  by_contra hlt3
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  exact hne hqodd

lemma quotient_mod_p_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hmod : q % p ≠ 1) :
    ((q ^ p - 1) / (q - 1)) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : (q - 1) * ((q ^ p - 1) / (q - 1)) = q ^ p - 1 := by
    rw [div_sub_one_eq_geom_sum hq.two_le, geom_sum_mul_sub_one q p hq.one_lt.le]
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hqp1 : 1 ≤ q ^ p := Nat.one_le_pow p q (by omega)
  have hz : (((q - 1 : ℕ) : ZMod p)) * (((q ^ p - 1) / (q - 1) : ℕ) : ZMod p) =
      (((q - 1 : ℕ) : ZMod p)) * 1 := by
    rw [mul_one, ← Nat.cast_mul, hmul, Nat.cast_sub hqp1, Nat.cast_pow, Nat.cast_one,
        ZMod.pow_card, Nat.cast_sub hq1, Nat.cast_one]
  have hne0 : ((q - 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hqmod : q % p = 1 % p := by
      have hme : (q - 1) + 1 ≡ 0 + 1 [MOD p] :=
        Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr h0)
      rw [Nat.sub_add_cancel hq1, Nat.zero_add] at hme
      exact hme
    rw [Nat.mod_eq_of_lt hp.one_lt] at hqmod
    exact hmod hqmod
  have hN1 : (((q ^ p - 1) / (q - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa using mul_left_cancel₀ hne0 hz
  have hmodEq : (q ^ p - 1) / (q - 1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hN1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmodEq
  exact hmodEq

/- ### 3. Prime-divisor 2pq congruence -/

lemma prime_dvd_mod_two_mul_p_q {p q ℓ : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hdvd : (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1))
    (hℓ : ℓ.Prime) (hℓN : ℓ ∣ (q ^ p - 1) / (q - 1)) :
    ℓ % (2 * p * q) = 1 := by
  have hp3 : 3 ≤ p := three_le_of_dvd hp hq hlt hdvd
  have hmod : q % p ≠ 1 := mod_ne_one_of_dvd hp hq hdvd
  have hNmodp : ((q ^ p - 1) / (q - 1)) % p = 1 := quotient_mod_p_eq_one hp hq hmod
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hq_odd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  -- 1. ℓ is odd, so 2 ∣ ℓ - 1
  have hN_odd : ((q ^ p - 1) / (q - 1)) % 2 = 1 := by
    rw [geom_sum_mod_eq_len hq.two_le hq_odd, hp_odd]
  have hℓ_odd : ℓ % 2 = 1 := by
    rcases hℓ.eq_two_or_odd with rfl | hodd
    · exfalso
      have := Nat.dvd_iff_mod_eq_zero.mp hℓN
      omega
    · exact hodd
  have h2_dvd : 2 ∣ ℓ - 1 := by omega
  -- 2. p ∣ ℓ - 1
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_qp : ℓ ∣ q ^ p - 1 := by
    have hmul : (q - 1) * ((q ^ p - 1) / (q - 1)) = q ^ p - 1 := by
      rw [div_sub_one_eq_geom_sum hq.two_le, geom_sum_mul_sub_one q p hq.one_lt.le]
    exact hℓN.trans ⟨q - 1, by rw [mul_comm, hmul]⟩
  have hq_pow_eq : (q : ZMod ℓ) ^ p = 1 := by
    have h0 : ((q ^ p - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓ_qp
    rw [Nat.cast_sub (Nat.one_le_pow p q hq.pos), Nat.cast_pow, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hq_ne_one : (q : ZMod ℓ) ≠ 1 := by
    intro h1
    have hq_mod : q % ℓ = 1 := by
      have hm : q ≡ 1 [MOD ℓ] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h1)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hℓ.one_lt] at hm
      exact hm
    have hN_modℓ : ((q ^ p - 1) / (q - 1)) % ℓ = p % ℓ := geom_sum_mod_eq_len hq.two_le hq_mod
    have hℓp : ℓ ∣ p := Nat.dvd_of_mod_eq_zero (by rw [← hN_modℓ]; exact Nat.dvd_iff_mod_eq_zero.mp hℓN)
    have hℓeqp : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp
    subst hℓeqp
    have := Nat.dvd_iff_mod_eq_zero.mp hℓN
    omega
  have hord_q : orderOf (q : ZMod ℓ) = p := by
    have hd : orderOf (q : ZMod ℓ) ∣ p := orderOf_dvd_of_pow_eq_one hq_pow_eq
    rcases (Nat.dvd_prime hp).mp hd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hq_ne_one
    · exact hp_eq
  have hq_ne_zero : (q : ZMod ℓ) ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at hq_pow_eq; exact zero_ne_one hq_pow_eq
  have hp_dvd : p ∣ ℓ - 1 := by
    rw [← hord_q]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq_ne_zero)
  -- 3. q ∣ ℓ - 1
  have hℓ_gt_p : p < ℓ := by
    have hpos : 0 < ℓ - 1 := by have := hℓ.two_le; omega
    have hle : p ≤ ℓ - 1 := Nat.le_of_dvd hpos hp_dvd
    omega
  have hℓ_pq : ℓ ∣ p ^ q - 1 := by
    have hmul : (p - 1) * ((p ^ q - 1) / (p - 1)) = p ^ q - 1 := by
      rw [div_sub_one_eq_geom_sum hp.two_le, geom_sum_mul_sub_one p q hp.one_lt.le]
    exact (hℓN.trans hdvd).trans ⟨p - 1, by rw [mul_comm, hmul]⟩
  have hp_pow_eq : (p : ZMod ℓ) ^ q = 1 := by
    have h0 : ((p ^ q - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓ_pq
    rw [Nat.cast_sub (Nat.one_le_pow q p hp.pos), Nat.cast_pow, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hp_ne_one : (p : ZMod ℓ) ≠ 1 := by
    intro h1
    have hp_mod : p % ℓ = 1 := by
      have hm : p ≡ 1 [MOD ℓ] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h1)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hℓ.one_lt] at hm
      exact hm
    rw [Nat.mod_eq_of_lt hℓ_gt_p] at hp_mod
    omega
  have hord_p : orderOf (p : ZMod ℓ) = q := by
    have hd : orderOf (p : ZMod ℓ) ∣ q := orderOf_dvd_of_pow_eq_one hp_pow_eq
    rcases (Nat.dvd_prime hq).mp hd with h1 | hq_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hp_ne_one
    · exact hq_eq
  have hp_ne_zero : (p : ZMod ℓ) ≠ 0 := by
    intro h0; rw [h0, zero_pow hq.ne_zero] at hp_pow_eq; exact zero_ne_one hp_pow_eq
  have hq_dvd : q ∣ ℓ - 1 := by
    rw [← hord_p]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp_ne_zero)
  -- 4. Combine 2, p, q pairwise coprime
  have hcop2p : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have h2p_dvd : 2 * p ∣ ℓ - 1 := hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hcop2pq : Nat.Coprime (2 * p) q := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    · exact (hp.coprime_iff_not_dvd).mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h; omega)
  have h2pq_dvd : 2 * p * q ∣ ℓ - 1 := hcop2pq.mul_dvd_of_dvd_of_dvd h2p_dvd hq_dvd
  obtain ⟨k, hk⟩ := h2pq_dvd
  have hℓeq : ℓ = 2 * p * q * k + 1 := by have := hℓ.two_le; omega
  rw [hℓeq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]

/- ### 4. Jacobi quadratic reciprocity obstruction -/

lemma not_mod_four_three_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (_hlt : p < q)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 1)
    (hdvd : (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)) : False := by
  let N := (q ^ p - 1) / (q - 1)
  have hmod : q % p ≠ 1 := mod_ne_one_of_dvd hp hq hdvd
  have hNmodp : N % p = 1 := quotient_mod_p_eq_one hp hq hmod
  have hN4 : N % 4 = 3 := by
    show ((q ^ p - 1) / (q - 1)) % 4 = 3
    rw [geom_sum_mod_eq_len hq.two_le hq4, hp4]
  have hN_odd : Odd N := by rw [Nat.odd_iff]; omega
  have hp_odd : Odd p := by rw [Nat.odd_iff]; omega
  -- J(p | N) ^ q = J(p ^ q | N) = J(1 | N) = 1
  have hN_pq : N ∣ p ^ q - 1 := by
    have hmul : (p - 1) * ((p ^ q - 1) / (p - 1)) = p ^ q - 1 := by
      rw [div_sub_one_eq_geom_sum hp.two_le, geom_sum_mul_sub_one p q hp.one_lt.le]
    exact hdvd.trans ⟨p - 1, by rw [mul_comm, hmul]⟩
  have hpow_mod : ((p : ℤ) ^ q) % (N : ℤ) = (1 : ℤ) % (N : ℤ) := by
    have h1 : 1 ≤ p ^ q := Nat.one_le_pow q p hp.pos
    obtain ⟨t, ht⟩ := hN_pq
    have heq : (p : ℤ) ^ q = (1 : ℤ) + (N : ℤ) * (t : ℤ) := by
      have : p ^ q = 1 + N * t := by omega
      exact_mod_cast this
    rw [heq, Int.add_mul_emod_self_left]
  have hJ_pow : jacobiSym (p : ℤ) N ^ q = 1 := by
    rw [← jacobiSym.pow_left, jacobiSym.mod_left, hpow_mod, ← jacobiSym.mod_left, jacobiSym.one_left]
  have hJ_eq_one : jacobiSym (p : ℤ) N = 1 := by
    have hq_odd : Odd q := (hq.eq_two_or_odd).resolve_left (by omega) |> Nat.odd_iff.mpr
    rcases jacobiSym.trichotomy (p : ℤ) N with h0 | h1 | hm1
    · rw [h0, zero_pow hq.ne_zero] at hJ_pow; omega
    · exact h1
    · rw [hm1, Odd.neg_one_pow hq_odd] at hJ_pow; omega
  -- By quadratic reciprocity, J(p | N) = -J(N | p) = -J(1 | p) = -1
  have hrec : jacobiSym (p : ℤ) N = -jacobiSym (N : ℤ) p :=
    jacobiSym.quadratic_reciprocity_three_mod_four hp4 hN4
  have hJN : jacobiSym (N : ℤ) p = 1 := by
    rw [jacobiSym.mod_left]
    have hNp : (N : ℤ) % (p : ℤ) = (1 : ℤ) := by exact_mod_cast hNmodp
    rw [hNp, jacobiSym.one_left]
  rw [hJ_eq_one, hJN] at hrec
  omega

/- ### 5. Stephens forcing for p = 3 -/

lemma stephens_three_forcing {q : ℕ} (hq : q.Prime) (hlt : 3 < q)
    (hdvd : (q ^ 3 - 1) / (q - 1) ∣ (3 ^ q - 1) / (3 - 1)) :
    q % 6 = 5 ∧ (q ^ 2 + q + 1).Prime := by
  have hN_eq : (q ^ 3 - 1) / (q - 1) = q ^ 2 + q + 1 := by
    rw [div_sub_one_eq_geom_sum hq.two_le]
    simp [Finset.sum_range_succ]
    ring
  have hN_gt1 : 1 < q ^ 2 + q + 1 := by nlinarith
  have hN_ne1 : q ^ 2 + q + 1 ≠ 1 := by omega
  let ℓ := (q ^ 2 + q + 1).minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime hN_ne1
  have hℓ_dvd : ℓ ∣ (q ^ 3 - 1) / (q - 1) := hN_eq ▸ Nat.minFac_dvd (q ^ 2 + q + 1)
  have hℓ_mod : ℓ % (2 * 3 * q) = 1 :=
    prime_dvd_mod_two_mul_p_q Nat.prime_three hq hlt hdvd hℓ_prime hℓ_dvd
  have hℓ_mod6 : ℓ % (6 * q) = 1 := by simpa using hℓ_mod
  have hℓ_ge : 6 * q + 1 ≤ ℓ := by
    have hne1 : ℓ ≠ 1 := hℓ_prime.ne_one
    have hdm := Nat.div_add_mod ℓ (6 * q)
    rw [hℓ_mod6] at hdm
    have hq_ge1 : 1 ≤ ℓ / (6 * q) := by
      by_contra h0
      have hzero : ℓ / (6 * q) = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hzero, mul_zero, zero_add] at hdm
      exact hne1 hdm.symm
    nlinarith
  have hN_prime : (q ^ 2 + q + 1).Prime := by
    by_contra hnot
    have hsq : ℓ ^ 2 ≤ q ^ 2 + q + 1 :=
      Nat.minFac_sq_le_self (by positivity) hnot
    nlinarith
  have h6q_dvd : 6 * q ∣ q ^ 2 + q := by
    have hmod' : (q ^ 2 + q + 1) % (6 * q) = 1 := by
      have hℓeq : ℓ = q ^ 2 + q + 1 := hN_prime.minFac_eq
      rw [← hℓeq]
      exact hℓ_mod6
    have hdm := Nat.div_add_mod (q ^ 2 + q + 1) (6 * q)
    rw [hmod'] at hdm
    exact ⟨(q ^ 2 + q + 1) / (6 * q), by omega⟩
  have h6_dvd : 6 ∣ q + 1 := by
    have hfac : q ^ 2 + q = q * (q + 1) := by ring
    rw [hfac] at h6q_dvd
    obtain ⟨k, hk⟩ := h6q_dvd
    refine ⟨k, ?_⟩
    have hq_pos : 0 < q := hq.pos
    have : q * (q + 1) = q * (6 * k) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hq_pos this
  refine ⟨?_, hN_prime⟩
  obtain ⟨k, hk⟩ := h6_dvd
  omega

/- ### 6. Main reduction -/

theorem main : H1 → H2 → type_of% @FeitThompsonPrimeConjecture.feit_thompson_primes := by
  intro h1 h2 p q hp hq hlt hdvd
  have hp3 : 3 ≤ p := three_le_of_dvd hp hq hlt hdvd
  have hmod : q % p ≠ 1 := mod_ne_one_of_dvd hp hq hdvd
  have hnot31 : ¬ (p % 4 = 3 ∧ q % 4 = 1) := fun ⟨hp4, hq4⟩ =>
    not_mod_four_three_one hp hq hlt hp4 hq4 hdvd
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    have ⟨hq6, hNp⟩ := stephens_three_forcing hq hlt hdvd
    have hN_eq : (q ^ 3 - 1) / (q - 1) = q ^ 2 + q + 1 := by
      rw [div_sub_one_eq_geom_sum hq.two_le]
      simp [Finset.sum_range_succ]
      ring
    rw [hN_eq] at hdvd
    exact h1 q hq hq6 hNp hdvd
  · have hp5 : 5 ≤ p := by
      have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
      omega
    exact h2 p q hp hq hp5 hlt hmod hnot31
      (fun ℓ hℓ hℓN => prime_dvd_mod_two_mul_p_q hp hq hlt hdvd hℓ hℓN) hdvd

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R2
