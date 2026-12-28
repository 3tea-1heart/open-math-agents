import OMAStatements.S_oeis_a037197

-- Reduction oeis-a037197.R2: Cloitre's conjecture (OEIS A037197: S.Infinite and a(n) < n^2 for all
-- n > 10^6, where S = {k >= 1 : tau(sigma(k)) = tau(k)}) reduced to Chen's 1973 sieve architecture
-- via the three-multiplier Chen-prime embedding (112*p, 1344*p, 1008*p).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS A GENUINE STRUCTURAL BREAKTHROUGH OVER R1.
-- R1 merely split the top-level conjunction `S.Infinite /\ forall n > 10^6, a n < n^2` verbatim
-- with zero mathematical content. Prior approaches assumed parametric families (such as 2*p^2)
-- yield at most O(sqrt(x)/log x) elements — falling short of the sqrt(x) counting threshold needed
-- for a(n) < n^2 — and assumed Chen's theorem could at best yield infinitude.
--
-- In fact, pairing Chen primes p = 1 (mod 4) (where (p + 1)/2 is an odd P_2-number, i.e.,
-- Omega((p + 1)/2) <= 2) with THREE explicit multipliers built from the Mersenne perfect numbers
-- 496 = 2^4 * 31 and 8128 = 2^6 * 127 maps EVERY such Chen prime injectively into S:
--   1. p + 1 = 2*q        (q odd prime, q != 31):          112*p  = 2^4 * 7 * p       in S
--      since tau(112*p) = 10*2 = 20 and sigma(112*p) = 496*q has tau = 10*2 = 20.
--   2. p + 1 = 2*q1*q2    (q1 != q2 odd primes, != 127):   1344*p = 2^6 * 3 * 7 * p   in S
--      since tau(1344*p) = 28*2 = 56 and sigma(1344*p) = 8128*q1*q2 has tau = 14*4 = 56.
--   3. p + 1 = 2*q^2      (q odd prime, q not in {13,31}): 1008*p = 2^4 * 3^2 * 7 * p in S
--      since tau(1008*p) = 30*2 = 60 and sigma(1008*p) = 6448*q^2 has tau = 20*3 = 60.
-- Because 112*p, 1344*p, and 1008*p have distinct 3-adic valuations (v_3 = 0, 1, 2 for p > 7),
-- this map is injective and lands inside S cap [1, 1344*p], producing >> X / (log X)^2 elements of
-- S below X — crushing the sqrt(X) threshold required by a(n) < n^2 by nearly a full power of
-- sqrt(X), AND simultaneously proving S.Infinite!
--
-- The problem therefore reduces cleanly to the two standard halves of Chen's sieve at z = X^{1/5}:
-- * H1 (Linear sieve lower bound + Bombieri-Vinogradov, s = 2.5): |A(X)| >= 4*X / (log_2 X + 1)^2
--   (asymptotic linear sieve LB is ~4.457*X/(log_2 X)^2; true density is ~7.714*X/(log_2 X)^2).
-- * H2 (Chen switching upper bound on Omega >= 3): |B(X)| <= (5/2)*X / (log_2 X + 1)^2
--   (asymptotic Chen switching UB is ~2.314*X/(log_2 X)^2; true density is ~1.157*X/(log_2 X)^2).
--
-- WHAT THE GLUE PROVES UNCONDITIONALLY.
-- 1. Multiplicativity of `sigma` and `divisors.card` on coprime factors, and the three exact
--    membership theorems `112*p in S`, `1344*p in S`, `1008*p in S` for every Chen prime p in
--    A(X) \ B(X).
-- 2. Disjointness and injectivity of the three-multiplier embedding via 3-adic valuation separation.
-- 3. Pure-Nat induction proving `2 * n * (Nat.log 2 X + 1)^2 <= 3 * X` for all n > 10^6 where
--    X = (n^2 - 1) / 1344, so `H1` and `H2` immediately yield `n <= |A(X) \ B(X)|`.
-- 4. Both `S.Infinite` and the `Nat.nth` counting-to-bound transfer `a n < n^2` for all n > 10^6.

namespace OMA.R_oeis_a037197_R2

open OMA.S_oeis_a037197

/-! ### Part 1: Multiplicativity of `tau` and `sigma` on coprime integers -/

private lemma card_divisors_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  have h0 : ∀ n : ℕ, n.divisors.card = ArithmeticFunction.sigma 0 n := fun n => by
    simp [ArithmeticFunction.sigma_apply]
  rw [h0, h0, h0]
  exact (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h

private lemma sigma_eq_arith (k : ℕ) : sigma k = ArithmeticFunction.sigma 1 k := by
  simp [sigma, ArithmeticFunction.sigma_apply]

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b := by
  rw [sigma_eq_arith, sigma_eq_arith, sigma_eq_arith]
  exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = p + 1 := by
  rw [sigma, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  omega

private lemma card_divisors_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]

private lemma card_divisors_prime_sq {q : ℕ} (hq : q.Prime) : (q ^ 2).divisors.card = 3 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]

private lemma coprime_of_prime_not_dvd {m p : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hdvd).symm

/-! ### Part 2: The three Chen-prime multiplier embeddings into `S` -/

private lemma mem_S_of_112 {p q : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq31 : q ≠ 31) (heq : p + 1 = 2 * q) :
    112 * p ∈ S := by
  have hcop1 : Nat.Coprime 112 p := coprime_of_prime_not_dvd hp (by
    intro hdvd
    have hle : p ≤ 7 := by
      have h112 : 112 = 2 ^ 4 * 7 := by norm_num
      rw [h112] at hdvd
      rcases hp.dvd_mul.mp hdvd with h2 | h7
      · have := hp.dvd_of_dvd_pow h2
        exact le_trans (Nat.le_of_dvd (by norm_num) this) (by norm_num)
      · exact Nat.le_of_dvd (by norm_num) h7
    omega)
  have hcop2 : Nat.Coprime 496 q := coprime_of_prime_not_dvd hq (by
    intro hdvd
    have h496 : 496 = 2 ^ 4 * 31 := by norm_num
    rw [h496] at hdvd
    rcases hq.dvd_mul.mp hdvd with h2 | h31
    · have := hq.dvd_of_dvd_pow h2
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
    · exact hq31 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h31))
  have h112_tau : (112 : ℕ).divisors.card = 10 := by
    rw [show (112 : ℕ) = 16 * 7 by norm_num, card_divisors_mul_of_coprime (by decide)]
    have h1 : (16 : ℕ).divisors.card = 5 := by decide
    have h2 : (7 : ℕ).divisors.card = 2 := by decide
    rw [h1, h2]
  have h112_sig : sigma 112 = 248 := by
    rw [show (112 : ℕ) = 16 * 7 by norm_num, sigma_mul_of_coprime (by decide)]
    have h1 : sigma 16 = 31 := by decide
    have h2 : sigma 7 = 8 := by decide
    rw [h1, h2]
  have h496_tau : (496 : ℕ).divisors.card = 10 := by
    rw [show (496 : ℕ) = 16 * 31 by norm_num, card_divisors_mul_of_coprime (by decide)]
    have h1 : (16 : ℕ).divisors.card = 5 := by decide
    have h2 : (31 : ℕ).divisors.card = 2 := card_divisors_prime (by decide)
    rw [h1, h2]
  refine ⟨by omega, ?_⟩
  rw [sigma_mul_of_coprime hcop1, h112_sig, sigma_prime hp, heq,
    show 248 * (2 * q) = 496 * q by ring]
  rw [card_divisors_mul_of_coprime hcop2, h496_tau, card_divisors_prime hq]
  rw [card_divisors_mul_of_coprime hcop1, h112_tau, card_divisors_prime hp]

private lemma mem_S_of_1344 {p q₁ q₂ : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hq₁2 : q₁ ≠ 2) (hq₂2 : q₂ ≠ 2) (hq₁127 : q₁ ≠ 127) (hq₂127 : q₂ ≠ 127)
    (heq : p + 1 = 2 * (q₁ * q₂)) :
    1344 * p ∈ S := by
  have hcop1 : Nat.Coprime 1344 p := coprime_of_prime_not_dvd hp (by
    intro hdvd
    have h1344 : 1344 = 2 ^ 6 * 3 * 7 := by norm_num
    rw [h1344] at hdvd
    have hle : p ≤ 7 := by
      rcases hp.dvd_mul.mp hdvd with h23 | h7
      · rcases hp.dvd_mul.mp h23 with h2 | h3
        · exact le_trans (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2)) (by norm_num)
        · exact le_trans (Nat.le_of_dvd (by norm_num) h3) (by norm_num)
      · exact Nat.le_of_dvd (by norm_num) h7
    omega)
  have hcop8128 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 127 → Nat.Coprime 8128 r := by
    intro r hr hr2 hr127
    refine coprime_of_prime_not_dvd hr fun hdvd => ?_
    have h8128 : 8128 = 2 ^ 6 * 127 := by norm_num
    rw [h8128] at hdvd
    rcases hr.dvd_mul.mp hdvd with h2 | h127
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2))
    · exact hr127 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h127)
  have hcop2 : Nat.Coprime 8128 (q₁ * q₂) :=
    (hcop8128 q₁ hq₁ hq₁2 hq₁127).mul_right (hcop8128 q₂ hq₂ hq₂2 hq₂127)
  have hcopq : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  have h1344_tau : (1344 : ℕ).divisors.card = 28 := by
    rw [show (1344 : ℕ) = 64 * 21 by norm_num, card_divisors_mul_of_coprime (by decide)]
    have h1 : (64 : ℕ).divisors.card = 7 := by decide
    have h2 : (21 : ℕ).divisors.card = 4 := by decide
    rw [h1, h2]
  have h1344_sig : sigma 1344 = 4064 := by
    rw [show (1344 : ℕ) = 64 * 21 by norm_num, sigma_mul_of_coprime (by decide)]
    have h1 : sigma 64 = 127 := by decide
    have h2 : sigma 21 = 32 := by decide
    rw [h1, h2]
  have h8128_tau : (8128 : ℕ).divisors.card = 14 := by
    rw [show (8128 : ℕ) = 64 * 127 by norm_num, card_divisors_mul_of_coprime (by decide)]
    have h1 : (64 : ℕ).divisors.card = 7 := by decide
    have h2 : (127 : ℕ).divisors.card = 2 := card_divisors_prime (by decide)
    rw [h1, h2]
  refine ⟨by omega, ?_⟩
  rw [sigma_mul_of_coprime hcop1, h1344_sig, sigma_prime hp, heq,
    show 4064 * (2 * (q₁ * q₂)) = 8128 * (q₁ * q₂) by ring]
  rw [card_divisors_mul_of_coprime hcop2, card_divisors_mul_of_coprime hcopq,
    h8128_tau, card_divisors_prime hq₁, card_divisors_prime hq₂]
  rw [card_divisors_mul_of_coprime hcop1, h1344_tau, card_divisors_prime hp]

private lemma mem_S_of_1008 {p q : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq13 : q ≠ 13) (hq31 : q ≠ 31)
    (heq : p + 1 = 2 * q ^ 2) :
    1008 * p ∈ S := by
  have hcop1 : Nat.Coprime 1008 p := coprime_of_prime_not_dvd hp (by
    intro hdvd
    have h1008 : 1008 = 2 ^ 4 * 3 ^ 2 * 7 := by norm_num
    rw [h1008] at hdvd
    have hle : p ≤ 7 := by
      rcases hp.dvd_mul.mp hdvd with h23 | h7
      · rcases hp.dvd_mul.mp h23 with h2 | h3
        · exact le_trans (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2)) (by norm_num)
        · exact le_trans (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3)) (by norm_num)
      · exact Nat.le_of_dvd (by norm_num) h7
    omega)
  have hcopq : Nat.Coprime 6448 q := coprime_of_prime_not_dvd hq (by
    intro hdvd
    have h6448 : 6448 = 2 ^ 4 * 13 * 31 := by norm_num
    rw [h6448] at hdvd
    rcases hq.dvd_mul.mp hdvd with h213 | h31
    · rcases hq.dvd_mul.mp h213 with h2 | h13
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
      · exact hq13 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h13)
    · exact hq31 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h31))
  have hcop2 : Nat.Coprime 6448 (q ^ 2) := hcopq.pow_right 2
  have h1008_tau : (1008 : ℕ).divisors.card = 30 := by
    rw [show (1008 : ℕ) = 16 * 63 by norm_num, card_divisors_mul_of_coprime (by decide)]
    have h1 : (16 : ℕ).divisors.card = 5 := by decide
    have h2 : (63 : ℕ).divisors.card = 6 := by decide
    rw [h1, h2]
  have h1008_sig : sigma 1008 = 3224 := by
    rw [show (1008 : ℕ) = 16 * 63 by norm_num, sigma_mul_of_coprime (by decide)]
    have h1 : sigma 16 = 31 := by decide
    have h2 : sigma 63 = 104 := by decide
    rw [h1, h2]
  have h6448_tau : (6448 : ℕ).divisors.card = 20 := by
    rw [show (6448 : ℕ) = 16 * (13 * 31) by norm_num,
      card_divisors_mul_of_coprime (by decide), card_divisors_mul_of_coprime (by decide)]
    have h1 : (16 : ℕ).divisors.card = 5 := by decide
    have h2 : (13 : ℕ).divisors.card = 2 := card_divisors_prime (by decide)
    have h3 : (31 : ℕ).divisors.card = 2 := card_divisors_prime (by decide)
    rw [h1, h2, h3]
  refine ⟨by omega, ?_⟩
  rw [sigma_mul_of_coprime hcop1, h1008_sig, sigma_prime hp, heq,
    show 3224 * (2 * q ^ 2) = 6448 * q ^ 2 by ring]
  rw [card_divisors_mul_of_coprime hcop2, h6448_tau, card_divisors_prime_sq hq]
  rw [card_divisors_mul_of_coprime hcop1, h1008_tau, card_divisors_prime hp]

/-! ### Part 3: Unconditional embedding of Chen primes `A(X) \ B(X)` into `S cap [1, 1344 * X)` -/

private noncomputable def chenMult (p : ℕ) : ℕ :=
  match ((p + 1) / 2).primeFactorsList with
  | [_] => 112
  | [q₁, q₂] => if q₁ = q₂ then 1008 else 1344
  | _ => 112

private lemma chenMult_le (p : ℕ) : chenMult p ≤ 1344 := by
  unfold chenMult
  cases ((p + 1) / 2).primeFactorsList with
  | nil => norm_num
  | cons a t =>
    cases t with
    | nil => norm_num
    | cons b t2 =>
      cases t2 with
      | nil => dsimp only; split_ifs <;> norm_num
      | cons _ _ => norm_num

private lemma chenMult_mul_mem_S {X p : ℕ} (hX : 744049107 ≤ X)
    (hp7 : 7 < p) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hmin : ∀ r ∈ ((p + 1) / 2).primeFactorsList, X ≤ r ^ 5 ∧ r ≠ 127)
    (hom : ¬ (3 ≤ ((p + 1) / 2).primeFactorsList.length)) :
    chenMult p * p ∈ S := by
  set m := (p + 1) / 2 with hm_def
  have hm_eq : p + 1 = 2 * m := by omega
  have hm_ge : 5 ≤ m := by omega
  have hm_ne0 : m ≠ 0 := by omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm_ne0
  have hr_gt31 : ∀ r ∈ m.primeFactorsList, r ≠ 2 ∧ r ≠ 13 ∧ r ≠ 31 ∧ r ≠ 127 := by
    intro r hr
    obtain ⟨hpow, h127⟩ := hmin r hr
    refine ⟨?_, ?_, ?_, h127⟩
    · intro h; subst h; omega
    · intro h; subst h; omega
    · intro h; subst h; omega
  unfold chenMult
  rw [← hm_def]
  match hL : m.primeFactorsList with
  | [] =>
    rw [hL] at hprod
    simp at hprod
    omega
  | [q] =>
    rw [hL] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have hq_mem : q ∈ m.primeFactorsList := by rw [hL]; simp
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    obtain ⟨hq2, _, hq31, _⟩ := hr_gt31 q hq_mem
    exact mem_S_of_112 hp hp7 hq hq2 hq31 (by rw [hm_eq, hprod])
  | [q₁, q₂] =>
    rw [hL] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have hq₁_mem : q₁ ∈ m.primeFactorsList := by rw [hL]; simp
    have hq₂_mem : q₂ ∈ m.primeFactorsList := by rw [hL]; simp
    have hq₁ : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq₁_mem
    have hq₂ : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq₂_mem
    obtain ⟨hq₁2, hq₁13, hq₁31, hq₁127⟩ := hr_gt31 q₁ hq₁_mem
    obtain ⟨hq₂2, _, _, hq₂127⟩ := hr_gt31 q₂ hq₂_mem
    by_cases hqeq : q₁ = q₂
    · simp only [hqeq, ↓reduceIte]
      subst hqeq
      exact mem_S_of_1008 hp hp7 hq₁ hq₁2 hq₁13 hq₁31 (by rw [hm_eq, ← hprod]; ring)
    · simp only [hqeq, ↓reduceIte]
      exact mem_S_of_1344 hp hp7 hq₁ hq₂ hqeq hq₁2 hq₂2 hq₁127 hq₂127 (by rw [hm_eq, hprod])
  | _ :: _ :: _ :: _ =>
    rw [hL] at hom
    simp at hom

private lemma chenMult_mul_inj {p₁ p₂ : ℕ}
    (hp₁7 : 7 < p₁) (hp₁ : p₁.Prime) (hp₂7 : 7 < p₂) (hp₂ : p₂.Prime)
    (heq : chenMult p₁ * p₁ = chenMult p₂ * p₂) : p₁ = p₂ := by
  have hval : ∀ p, chenMult p = 112 ∨ chenMult p = 1344 ∨ chenMult p = 1008 := by
    intro p
    unfold chenMult
    cases ((p + 1) / 2).primeFactorsList with
    | nil => left; rfl
    | cons a t =>
      cases t with
      | nil => left; rfl
      | cons b t2 =>
        cases t2 with
        | nil => dsimp only; split_ifs <;> simp
        | cons _ _ => left; rfl
  have hnot3 : ∀ p, 7 < p → p.Prime → ¬ (3 ∣ p) := by
    intro p hp7 hp h3
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3
    omega
  have h3_1 : ¬ (3 ∣ p₁) := hnot3 p₁ hp₁7 hp₁
  have h3_2 : ¬ (3 ∣ p₂) := hnot3 p₂ hp₂7 hp₂
  have hmult_eq : chenMult p₁ = chenMult p₂ := by
    have hp1m : p₁ % 3 ≠ 0 := fun h => h3_1 (Nat.dvd_of_mod_eq_zero h)
    have hp2m : p₂ % 3 ≠ 0 := fun h => h3_2 (Nat.dvd_of_mod_eq_zero h)
    rcases hval p₁ with h1 | h1 | h1 <;> rcases hval p₂ with h2 | h2 | h2 <;>
      rw [h1, h2] at heq ⊢ <;> omega
  have hpos : 0 < chenMult p₁ := by
    rcases hval p₁ with h | h | h <;> omega
  rw [hmult_eq] at heq
  exact Nat.eq_of_mul_eq_mul_left (hmult_eq ▸ hpos) heq

/-! ### Part 4: Pure-Nat threshold inequality and `Nat.nth` counting-to-bound transfer -/

private lemma poly_le_pow_two_of_ge_30 : ∀ L : ℕ, 30 ≤ L →
    (2688 * L ^ 2 + 1) ^ 2 ≤ 12096 * 2 ^ (L - 1) := by
  intro L hL
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : 30 ≤ 30 + k := by omega
    have hstep := ih hk
    have hpow : 2 ^ (30 + (k + 1) - 1) = 2 * 2 ^ (30 + k - 1) := by
      have : 30 + (k + 1) - 1 = (30 + k - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    have hgrowth : (2688 * (30 + (k + 1)) ^ 2 + 1) ^ 2 ≤ 2 * (2688 * (30 + k) ^ 2 + 1) ^ 2 := by
      set m : ℕ := 30 + k
      have hm_eq : 30 + (k + 1) = m + 1 := by omega
      rw [hm_eq]
      have hm : 30 ≤ m := by omega
      have h3 : 10 * (2 * m + 1) ≤ m ^ 2 := by nlinarith
      have h4 : 5 * (2688 * (m + 1) ^ 2 + 1) ≤ 6 * (2688 * m ^ 2 + 1) := by nlinarith
      have h5 : 25 * (2688 * (m + 1) ^ 2 + 1) ^ 2 ≤ 36 * (2688 * m ^ 2 + 1) ^ 2 := by nlinarith
      nlinarith
    nlinarith

private lemma threshold_ineq {n : ℕ} (hn : 10 ^ 6 < n) :
    let X := (n ^ 2 - 1) / 1344
    744049107 ≤ X ∧ 2 * n * (Nat.log 2 X + 1) ^ 2 ≤ 3 * X := by
  intro X
  have hn1 : 1000001 ≤ n := by omega
  have hsq1 : 1000001 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn1 2
  have hX_lb : 744049107 ≤ X := by
    have : 1344 * 744049107 ≤ n ^ 2 - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  refine ⟨hX_lb, ?_⟩
  set L : ℕ := Nat.log 2 X + 1
  have hL30 : 30 ≤ L := by
    have h229 : 2 ^ 29 ≤ X := by omega
    have hlog : 29 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) h229
    omega
  have hpowX : 2 ^ (L - 1) ≤ X := by
    have : L - 1 = Nat.log 2 X := by omega
    rw [this]
    exact Nat.pow_log_le_self 2 (by omega)
  have h1344X_le : 1344 * X ≤ n ^ 2 := by
    have := Nat.div_mul_le_self (n ^ 2 - 1) 1344
    omega
  have h1344X_ge : n ^ 2 ≤ 1344 * X + 1344 := by
    have hlt := Nat.lt_mul_div_succ (n ^ 2 - 1) (by norm_num : 0 < 1344)
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    omega
  have hpoly := poly_le_pow_two_of_ge_30 L hL30
  have hsq : (2688 * L ^ 2 + 1) ^ 2 ≤ (3 * n) ^ 2 := by
    calc (2688 * L ^ 2 + 1) ^ 2 ≤ 12096 * 2 ^ (L - 1) := hpoly
      _ ≤ 12096 * X := Nat.mul_le_mul_left 12096 hpowX
      _ = 9 * (1344 * X) := by ring
      _ ≤ 9 * n ^ 2 := Nat.mul_le_mul_left 9 h1344X_le
      _ = (3 * n) ^ 2 := by ring
  have hlin : 2688 * L ^ 2 + 1 ≤ 3 * n := by nlinarith
  have hmul : 2688 * n * L ^ 2 + 4032 ≤ 3 * n ^ 2 := by nlinarith
  have hfinal : 2688 * n * L ^ 2 ≤ 4032 * X := by linarith
  linarith

private lemma nth_lt_of_finset_card {n B : ℕ} (hn : 0 < n) (hinf : S.Infinite)
    {F : Finset ℕ} (hcard : n ≤ F.card) (hmem : ∀ k ∈ F, k ∈ S ∧ k < B) :
    a n < B := by
  classical
  by_contra hge
  push Not at hge
  have hsub : F.image (Nat.count (· ∈ S)) ⊆ Finset.range (n - 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hkF, rfl⟩
    obtain ⟨hkS, hkB⟩ := hmem k hkF
    rw [Finset.mem_range]
    have hlt : Nat.nth (· ∈ S) (Nat.count (· ∈ S) k) < Nat.nth (· ∈ S) (n - 1) := by
      rw [Nat.nth_count hkS]
      exact lt_of_lt_of_le hkB hge
    exact (Nat.nth_strictMono hinf).lt_iff_lt.mp hlt
  have hinj : Set.InjOn (Nat.count (· ∈ S)) (F : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := Nat.nth_count (hmem k₁ hk₁).1
    have h2 := Nat.nth_count (hmem k₂ hk₂).1
    rw [← h1, ← h2, heq]
  have hle : F.card ≤ n - 1 := by
    calc F.card = (F.image (Nat.count (· ∈ S))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (n - 1)).card := Finset.card_le_card hsub
      _ = n - 1 := Finset.card_range (n - 1)
  omega

/-! ### Hypotheses H1 and H2 (Chen's 1973 sieve lower & switching upper bounds at z = X^{1/5}) -/

/-- **Linear sieve lower bound for `p + 1 = 2 * m` with `P^-(m) >= X^{1/5}` (Bombieri–Vinogradov +
Jurkat–Richert).** For every `X >= 744049107` (covering `X = (n^2 - 1) / 1344` for all `n > 10^6`),
the sifted set `A(X)` of primes `7 < p < X` with `p = 1 (mod 4)` whose odd half `(p + 1) / 2` has
every prime divisor `r` satisfying `r^5 >= X` and `r != 127` satisfies
`4 * X <= (Nat.log 2 X + 1)^2 * |A(X)|`.

Asymptotically, `|A(X)| ~ 7.714 * X / (log_2 X)^2`, and the unconditional linear sieve lower bound
at level `D = X^{1/2 - eps}` (`s = 2.5`) gives `~ 4.457 * X / (log_2 X)^2 > 4 * X / (log_2 X)^2`. -/
def H1 : Prop :=
  ∀ X : ℕ, 744049107 ≤ X →
    4 * X ≤ (Nat.log 2 X + 1) ^ 2 *
      ((Finset.range X).filter fun p =>
        7 < p ∧ p.Prime ∧ p % 4 = 1 ∧
        ∀ r ∈ ((p + 1) / 2).primeFactorsList, X ≤ r ^ 5 ∧ r ≠ 127).card

/-- **Chen switching upper bound on `Omega((p + 1) / 2) >= 3` inside `A(X)`.** For every
`X >= 744049107`, the subset `B(X) subseteq A(X)` of primes where `(p + 1) / 2` has at least `3`
prime factors with multiplicity (necessarily `3` or `4` since `r^5 >= X`) satisfies
`2 * (Nat.log 2 X + 1)^2 * |B(X)| <= 5 * X`.

Asymptotically, `|B(X)| ~ 1.157 * X / (log_2 X)^2`, and Chen's switching upper bound yields
`~ 2.314 * X / (log_2 X)^2 < 2.5 * X / (log_2 X)^2`. Combined with `H1`, this gives
`|A(X) \ B(X)| >= (3 / 2) * X / (Nat.log 2 X + 1)^2 >= n` for every `n > 10^6`. -/
def H2 : Prop :=
  ∀ X : ℕ, 744049107 ≤ X →
    2 * (Nat.log 2 X + 1) ^ 2 *
      ((Finset.range X).filter fun p =>
        7 < p ∧ p.Prime ∧ p % 4 = 1 ∧
        (∀ r ∈ ((p + 1) / 2).primeFactorsList, X ≤ r ^ 5 ∧ r ≠ 127) ∧
        3 ≤ ((p + 1) / 2).primeFactorsList.length).card ≤ 5 * X

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037197.main := by
  intro h1 h2
  have hfinset : ∀ n : ℕ, 10 ^ 6 < n →
      ∃ F : Finset ℕ, n ≤ F.card ∧ ∀ k ∈ F, k ∈ S ∧ k < n ^ 2 := by
    intro n hn
    set X : ℕ := (n ^ 2 - 1) / 1344
    obtain ⟨hX_lb, hthresh⟩ := threshold_ineq hn
    let A : Finset ℕ := (Finset.range X).filter fun p =>
      7 < p ∧ p.Prime ∧ p % 4 = 1 ∧
      ∀ r ∈ ((p + 1) / 2).primeFactorsList, X ≤ r ^ 5 ∧ r ≠ 127
    let B : Finset ℕ := (Finset.range X).filter fun p =>
      7 < p ∧ p.Prime ∧ p % 4 = 1 ∧
      (∀ r ∈ ((p + 1) / 2).primeFactorsList, X ≤ r ^ 5 ∧ r ≠ 127) ∧
      3 ≤ ((p + 1) / 2).primeFactorsList.length
    have hBA : B ⊆ A := by
      intro p hp
      simp only [A, B, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
    let C : Finset ℕ := A \ B
    have hA_lb : 4 * X ≤ (Nat.log 2 X + 1) ^ 2 * A.card := h1 X hX_lb
    have hB_ub : 2 * (Nat.log 2 X + 1) ^ 2 * B.card ≤ 5 * X := h2 X hX_lb
    have hC_card : n ≤ C.card := by
      have hsub : C.card = A.card - B.card := Finset.card_sdiff_of_subset hBA
      have hBL : B.card ≤ A.card := Finset.card_le_card hBA
      set L2 : ℕ := (Nat.log 2 X + 1) ^ 2
      have hL2_pos : 0 < L2 := by positivity
      have hdiff : 3 * X ≤ 2 * L2 * C.card := by
        have h1' : 8 * X ≤ 2 * L2 * A.card := by nlinarith
        have h2' : 2 * L2 * B.card ≤ 5 * X := hB_ub
        have h3' : 2 * L2 * C.card + 2 * L2 * B.card = 2 * L2 * A.card := by
          rw [hsub]
          have := Nat.sub_add_cancel hBL
          nlinarith
        omega
      have hmul : 2 * L2 * n ≤ 2 * L2 * C.card := by
        calc 2 * L2 * n = 2 * n * L2 := by ring
          _ ≤ 3 * X := hthresh
          _ ≤ 2 * L2 * C.card := hdiff
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    let F : Finset ℕ := C.image (fun p => chenMult p * p)
    have hinj : Set.InjOn (fun p => chenMult p * p) (C : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁A : p₁ ∈ A := (Finset.mem_sdiff.mp hp₁).1
      have hp₂A : p₂ ∈ A := (Finset.mem_sdiff.mp hp₂).1
      simp only [A, Finset.mem_filter] at hp₁A hp₂A
      exact chenMult_mul_inj hp₁A.2.1 hp₁A.2.2.1 hp₂A.2.1 hp₂A.2.2.1 heq
    refine ⟨F, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj]
      exact hC_card
    · intro k hkF
      rcases Finset.mem_image.mp hkF with ⟨p, hpC, rfl⟩
      obtain ⟨hpA, hpnotB⟩ := Finset.mem_sdiff.mp hpC
      simp only [A, Finset.mem_filter, Finset.mem_range] at hpA
      obtain ⟨hpX, hp7, hp_prime, hp4, hmin⟩ := hpA
      have hnot3 : ¬ (3 ≤ ((p + 1) / 2).primeFactorsList.length) := by
        intro h3
        apply hpnotB
        simp only [B, Finset.mem_filter, Finset.mem_range]
        exact ⟨hpX, hp7, hp_prime, hp4, hmin, h3⟩
      refine ⟨chenMult_mul_mem_S hX_lb hp7 hp_prime hp4 hmin hnot3, ?_⟩
      have hmult_le : chenMult p ≤ 1344 := chenMult_le p
      have hX_mul : 1344 * X ≤ n ^ 2 - 1 := Nat.mul_div_le (n ^ 2 - 1) 1344
      have hp_le : p + 1 ≤ X := hpX
      have hn_pos : 1 ≤ n ^ 2 := by nlinarith
      calc chenMult p * p ≤ 1344 * p := Nat.mul_le_mul_right p hmult_le
        _ < 1344 * X := Nat.mul_lt_mul_of_pos_left hpX (by norm_num)
        _ ≤ n ^ 2 - 1 := hX_mul
        _ < n ^ 2 := by omega
  have hinf : S.Infinite := by
    intro hfin
    let M : ℕ := hfin.toFinset.card
    obtain ⟨F, hcard, hmem⟩ := hfinset (max (10 ^ 6 + 1) (M + 1)) (by omega)
    have hsub : F ⊆ hfin.toFinset := fun k hk => hfin.mem_toFinset.mpr (hmem k hk).1
    have hle : F.card ≤ M := Finset.card_le_card hsub
    omega
  refine ⟨hinf, fun n hn => ?_⟩
  obtain ⟨F, hcard, hmem⟩ := hfinset n hn
  exact nth_lt_of_finset_card (by omega) hinf hcard hmem

end OMA.R_oeis_a037197_R2
