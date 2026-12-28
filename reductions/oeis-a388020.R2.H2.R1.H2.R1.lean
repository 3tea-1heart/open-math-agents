import OMAReductions.R_oeis_a388020_R2_H2_R1

-- Reduction oeis-a388020.R2.H2.R1.H2.R1 of step oeis-a388020.R2.H2.R1.H2
-- Credit: @winsid96

/-!
# Recovering the Euler parameters from the square part

Set x = 2s² and y = σ(s²). In a solution with k ≥ 2, dividing x by
x − y gives quotient q and remainder r = gcd(x,y). Then y / r = q^k
recovers k. The reverse implication uses just the quotient and power
identities. Thus both remaining problems have only s as a free input.

Split according to the square classes modulo q of the prime factors of s.
If all are squares, reciprocity rules out any prime 3 mod 4 dividing
q^((k+1)/2) + 1. In the mixed case every nonsquare prime contributes
its entire local divisor sum to r, with multiplicities retained across
the product. The two remaining exclusions are open.
-/

namespace OMA.R_oeis_a388020_R2_H2_R1_H2_R1

open Finset OMA.S_oeis_a388020 Classical

/-- The case where every prime factor is a square modulo the recovered
prime. The latter must then be one modulo eight. -/
def H1 : Prop :=
  ∀ s : ℕ, Odd s →
    let x := 2 * s ^ 2
    let y := sigma (s ^ 2)
    let d := x - y
    let q := x / d
    let r := x % d
    let k := Nat.log q (y / r)
    y < x → 0 < r → Nat.gcd x y = r →
    300 < q → q.Prime → q % 4 = 1 → q.Coprime s → 5 ≤ k → k % 4 = 1 →
    (q + 1) / 2 ∣ s ^ 2 → q ^ ((k + 1) / 2) + 1 ∣ x →
    q % 8 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ q ^ ((k + 1) / 2) + 1 → p % 4 ≠ 3) →
    (∀ p ∈ s.primeFactors, IsSquare (p : ZMod q)) →
    y ≠ q ^ k * r

/-- The other case requires the product of the full local divisor sums
for all nonsquare primes to divide the recovered remainder. -/
def H2 : Prop :=
  ∀ s : ℕ, Odd s →
    let x := 2 * s ^ 2
    let y := sigma (s ^ 2)
    let d := x - y
    let q := x / d
    let r := x % d
    let k := Nat.log q (y / r)
    y < x → 0 < r → Nat.gcd x y = r →
    300 < q → q.Prime → q % 4 = 1 → q.Coprime s → 5 ≤ k → k % 4 = 1 →
    (q + 1) / 2 ∣ s ^ 2 → q ^ ((k + 1) / 2) + 1 ∣ x →
    let U := s.primeFactors.filter (fun p : ℕ => ¬ IsSquare (p : ZMod q))
    U.Nonempty → (∃ p ∈ s.primeFactors, IsSquare (p : ZMod q)) → 13 ≤ r →
    (∏ p ∈ U, ∑ i ∈ range (2 * s.factorization p + 1), p ^ i) ∣ r →
    y ≠ q ^ k * r

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/Erdos470.erdos_470.variants.weird_pos_density.R1.H3.lean#L119-L133 (via LTS Wiki)
lemma coprime_pow_sigma {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.Coprime (p ^ k) (∑ d ∈ (p ^ k).divisors, d) := by
  cases k with
  | zero => simp
  | succ k =>
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hp, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
    intro h
    have h1 : p ∣ ∑ i ∈ Finset.range (k + 1), p ^ (i + 1) := by
      apply Finset.dvd_sum
      intro i _
      exact dvd_pow_self p (by omega)
    have h2 : p ∣ p ^ 0 := (Nat.dvd_add_right h1).1 h
    rw [pow_zero] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

/-- In any putative solution the geometric progression and the top
power are coprime. The quotient, remainder and integer logarithm recover
the prime, common factor and exponent, respectively. -/
theorem recover {q k x y : ℕ} (hq : q.Prime) (hk : 2 ≤ k) (hx : 0 < x)
    (he : (∑ i ∈ range (k + 1), q ^ i) * y = q ^ k * x) :
    let d := x - y
    let r := x % d
    y < x ∧ x / d = q ∧ 0 < r ∧ Nat.log q (y / r) = k ∧
      y = q ^ k * r ∧ x = (∑ i ∈ range (k + 1), q ^ i) * r ∧
      Nat.gcd x y = r := by
  intro d r
  let b := ∑ i ∈ range k, q ^ i
  let a := ∑ i ∈ range (k + 1), q ^ i
  have hb : 1 < b := by
    have hle : ∑ i ∈ range 2, q ^ i ≤ b :=
      sum_le_sum_of_subset_of_nonneg (range_mono hk) (by intros; exact Nat.zero_le _)
    rw [geom_sum_two] at hle
    have := hq.pos
    omega
  have hau : a = q * b + 1 := geom_sum_succ
  have hav : a = q ^ k + b := geom_sum_succ'
  have hc : Nat.Coprime (q ^ k) a := by
    have h := coprime_pow_sigma hq k
    rw [Nat.sum_divisors_prime_pow hq] at h
    exact h
  have hdiv : q ^ k ∣ a * y := ⟨x, he⟩
  obtain ⟨w, hw⟩ := hc.dvd_of_dvd_mul_left hdiv
  have hxw : x = a * w := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos k)
    rw [← he, hw]
    unfold a
    ring
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h => by rw [hxw, h, mul_zero] at hx; omega
  have hd : d = b * w := by
    unfold d
    rw [hxw, hav, add_mul, hw]
    omega
  have hlt : w < d := by
    rw [hd]
    simpa using Nat.mul_lt_mul_of_pos_right hb hw0
  have hde : x = w + q * d := by
    rw [hxw, hau, hd]
    ring
  have hr : r = w := by
    unfold r
    rw [hde, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hquot : x / d = q := by
    rw [hde, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
  have hy : y < x := by unfold d at hlt; omega
  rw [hr]
  refine ⟨hy, hquot, hw0, ?_, hw, hxw, ?_⟩
  · rw [hw, Nat.mul_div_cancel _ hw0, Nat.log_pow hq.one_lt]
  · rw [hxw, hw, Nat.gcd_mul_right, hc.symm.gcd_eq_one, one_mul]

/-- Conversely the single residual power test suffices. -/
theorem rebuild {x y q k : ℕ} (hq : 1 < q) (hy : y < x)
    (hquot : x / (x - y) = q) (hpow : y = q ^ k * (x % (x - y))) :
    (∑ i ∈ range (k + 1), q ^ i) * y = q ^ k * x := by
  let d := x - y
  let r := x % d
  let b := ∑ i ∈ range k, q ^ i
  have h1 : r + q * d = x := by
    rw [← hquot, mul_comm]
    exact Nat.mod_add_div x d
  have h2 : d + q ^ k * r = x := by
    rw [show q ^ k * r = y from hpow.symm]
    exact Nat.sub_add_cancel hy.le
  have hg : q * b + 1 = q ^ k + b := geom_sum_succ.symm.trans geom_sum_succ'
  have h3 : r + q * (b * r) = b * r + q ^ k * r := by
    linarith only [congrArg (fun z : ℕ => z * r) hg]
  have hd : d = b * r := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [hj, Nat.succ_mul] at h1 h3
    rw [hj] at h2
    apply Nat.eq_of_mul_eq_mul_left (show 0 < j by omega)
    omega
  have hx : x = (q ^ k + b) * r := by
    rw [hd] at h2
    rw [add_mul, add_comm]
    exact h2.symm
  rw [geom_sum_succ']
  change (q ^ k + b) * y = q ^ k * x
  calc
    (q ^ k + b) * y = (q ^ k + b) * (q ^ k * r) := congrArg _ hpow
    _ = q ^ k * ((q ^ k + b) * r) := by ring
    _ = q ^ k * x := congrArg _ hx.symm

end

section

/-- A divisor of an odd-length geometric sum sees the base as a square.
The explicit square root is p^(t+1). -/
lemma square_of_geom {p q t : ℕ} (hd : q ∣ ∑ i ∈ range (2 * t + 1), p ^ i) :
    IsSquare (p : ZMod q) := by
  have hz : (∑ i ∈ range (2 * t + 1), (p : ZMod q) ^ i) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hp : (p : ZMod q) ^ (2 * t + 1) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hz, zero_mul]
  refine ⟨(p : ZMod q) ^ (t + 1), ?_⟩
  rw [← pow_add, show t + 1 + (t + 1) = 2 * t + 1 + 1 by omega,
    pow_succ, hp, one_mul]

/-- All the full local sums from nonsquare primes divide the same
remainder, even if the different sums share prime factors. -/
theorem nonresidue_product {q k s r : ℕ} (hq : q.Prime) (hs : 0 < s)
    (he : sigma (s ^ 2) = q ^ k * r) :
    (∏ p ∈ s.primeFactors.filter (fun p : ℕ => ¬ IsSquare (p : ZMod q)),
      ∑ i ∈ range (2 * s.factorization p + 1), p ^ i) ∣ r := by
  classical
  let U := s.primeFactors.filter (fun p : ℕ => ¬ IsSquare (p : ZMod q))
  let F := fun p : ℕ => ∑ i ∈ range (2 * s.factorization p + 1), p ^ i
  have heq : sigma (s ^ 2) = ∏ p ∈ s.primeFactors, F p := by
    unfold sigma
    rw [Nat.sum_divisors (by positivity), Nat.primeFactors_pow s (by decide : 2 ≠ 0)]
    simp only [F, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hd : (∏ p ∈ U, F p) ∣ q ^ k * r := by
    rw [← he, heq]
    exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hc : Nat.Coprime q (∏ p ∈ U, F p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact hq.coprime_iff_not_dvd.mpr fun h => (mem_filter.mp hp).2 (square_of_geom h)
  exact (hc.symm.pow_right k).dvd_of_dvd_mul_left hd

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a259503.R1.lean#L13-L37 (via LTS Wiki)
lemma exists_prime_dvd_mod_four_eq_three :
    ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    rcases hpm with ⟨q, rfl⟩
    have hp_odd : p % 4 = 1 ∨ p % 4 = 3 := by
      have hp_not_2 : ¬ 2 ∣ p := by
        intro h2
        have : 2 ∣ p * q := dvd_mul_of_dvd_left h2 q
        omega
      omega
    rcases hp_odd with hp1 | hp3
    · have hq3 : q % 4 = 3 := by
        have hm' : (p * q) % 4 = 3 := hm
        rw [Nat.mul_mod, hp1] at hm'
        omega
      have hp2 : 2 ≤ p := hp.two_le
      have hq_pos : 0 < q := by omega
      have hq_lt : q < p * q := by nlinarith
      obtain ⟨r, hr, hr3, hrq⟩ := ih q hq_lt hq3
      exact ⟨r, hr, hr3, dvd_mul_of_dvd_right hrq p⟩
    · exact ⟨p, hp, hp3, ⟨q, rfl⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/PerfectNumbers.odd_perfect_number_conjecture.R1.H3.R2.lean#L26-L35 (via LTS Wiki)
theorem add_one_dvd_even_geom_sum (p k : ℕ) :
    p + 1 ∣ ∑ i ∈ Finset.range (2 * k), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    simp only [Finset.sum_range_succ]
    rw [add_assoc, pow_succ p (2 * k)]
    apply dvd_add ih
    exact ⟨p ^ (2 * k), by ring⟩

lemma forced_half {q k s r : ℕ} (hq : q % 4 = 1) (hk : k % 4 = 1)
    (he : 2 * s ^ 2 = (∑ i ∈ range (k + 1), q ^ i) * r) :
    (q + 1) / 2 ∣ s ^ 2 := by
  have h : q + 1 ∣ ∑ i ∈ range (k + 1), q ^ i := by
    have ht := add_one_dvd_even_geom_sum q ((k + 1) / 2)
    rw [show 2 * ((k + 1) / 2) = k + 1 by omega] at ht
    exact ht
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
  rw [show 2 * ((q + 1) / 2) = q + 1 by omega, he]
  exact dvd_mul_of_dvd_left h _

/-- If all primes of s are squares modulo q, the special prime must
be one modulo eight. Otherwise (q+1)/2 forces a nonsquare divisor of s. -/
theorem mod_eight {q s : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (hs : 0 < s)
    (hdiv : (q + 1) / 2 ∣ s ^ 2)
    (hall : ∀ p ∈ s.primeFactors, IsSquare (p : ZMod q)) : q % 8 = 1 := by
  by_contra h8
  obtain ⟨p, hp, hp3, hd⟩ :=
    exists_prime_dvd_mod_four_eq_three ((q + 1) / 2) (by omega)
  have hps : p ∣ s := hp.dvd_of_dvd_pow (hd.trans hdiv)
  have hpq : p ∣ q + 1 := by
    rw [show q + 1 = 2 * ((q + 1) / 2) by omega]
    exact dvd_mul_of_dvd_right hd _
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hr := hall p (Nat.mem_primeFactors.mpr ⟨hp, hps, hs.ne'⟩)
  have hqr : IsSquare (q : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq4 hp2).mp hr
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hpq
  rw [Nat.cast_add, Nat.cast_one] at hzero
  rw [eq_neg_of_add_eq_zero_left hzero] at hqr
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hqr) hp3

end

section

/-- The middle factor of the even length geometric sum is forced,
irrespective of the square classes of the primes of s. -/
theorem middle_factor {q k s r : ℕ} (hk : k % 4 = 1)
    (he : 2 * s ^ 2 = (∑ i ∈ range (k + 1), q ^ i) * r) :
    q ^ ((k + 1) / 2) + 1 ∣ 2 * s ^ 2 := by
  let u := (k + 1) / 2
  have split : (∑ i ∈ range (k + 1), q ^ i) =
      (q ^ u + 1) * ∑ i ∈ range u, q ^ i := by
    rw [show k + 1 = u + u by unfold u; omega, sum_range_add, add_mul, one_mul,
      Finset.mul_sum, add_comm]
    simp only [pow_add]
  rw [he, split, mul_assoc]
  exact dvd_mul_right _ _

theorem forced_nonsquare {q p s u : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hp : p.Prime) (hp3 : p % 4 = 3) (hd : p ∣ q ^ u + 1)
    (hf : q ^ u + 1 ∣ 2 * s ^ 2) :
    p ∣ s ∧ ¬ IsSquare (p : ZMod q) := by
  have hp2 : p ≠ 2 := by omega
  have hps : p ∣ s := by
    have h2 : ¬ p ∣ 2 := by
      intro h
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
      · exact hp.ne_one h
      · exact hp2 h
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp (hd.trans hf)).resolve_left h2)
  refine ⟨hps, ?_⟩
  intro hsq
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hqr : IsSquare (q : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq4 hp2).mp hsq
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz
  have h := hqr.pow u
  rw [eq_neg_of_add_eq_zero_left hz] at h
  exact (ZMod.exists_sq_eq_neg_one_iff.mp h) hp3

/-- The prime power on the right needs at least one square contributor. -/
lemma square_contributor {q k s r : ℕ} (hq : q.Prime) (hk : 0 < k)
    (hs : 0 < s) (he : sigma (s ^ 2) = q ^ k * r) :
    ∃ p ∈ s.primeFactors, IsSquare (p : ZMod q) := by
  have hd : q ∣ sigma (s ^ 2) := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_pow_self q hk.ne') r
  unfold sigma at hd
  rw [Nat.sum_divisors (by positivity), Nat.primeFactors_pow s (by decide : 2 ≠ 0)] at hd
  obtain ⟨p, hp, hdiv⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hdiv
  exact ⟨p, hp, square_of_geom hdiv⟩

end

lemma product_lower {s r : ℕ} {U : Finset ℕ} (hs : Odd s) (hr : 0 < r)
    (hne : U.Nonempty) (hU : U ⊆ s.primeFactors)
    (hdiv : (∏ p ∈ U, ∑ i ∈ range (2 * s.factorization p + 1), p ^ i) ∣ r) :
    13 ≤ r := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpr, hps, hs0⟩ := Nat.mem_primeFactors.mp (hU hp)
  have ho : Odd p := hs.of_dvd_nat hps
  have hp3 : 3 ≤ p := by
    have ht := hpr.two_le
    obtain ⟨j, hj⟩ := ho
    omega
  have hpow := hpr.factorization_pos_of_dvd hs0 hps
  have hpart : (∑ i ∈ range (2 * s.factorization p + 1), p ^ i) ∣ r :=
    (dvd_prod_of_mem (fun a => ∑ i ∈ range (2 * s.factorization a + 1), a ^ i) hp).trans hdiv
  have h3 : 13 ≤ ∑ i ∈ range 3, p ^ i := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, sum_range_succ, geom_sum_two]
    nlinarith
  exact h3.trans ((sum_le_sum_of_subset_of_nonneg
    (range_mono (show 3 ≤ 2 * s.factorization p + 1 by omega))
    (fun _ _ _ => Nat.zero_le _)).trans (Nat.le_of_dvd hr hpart))

/-- Any counterexample to either one-variable assertion reconstructs
a counterexample to the original three-variable inequality. -/
theorem converse (h : OMA.R_oeis_a388020_R2_H2_R1.H2) : H1 ∧ H2 := by
  have aux (s q k : ℕ) (hs : Odd s) (hy : sigma (s ^ 2) < 2 * s ^ 2)
      (hquot : 2 * s ^ 2 / (2 * s ^ 2 - sigma (s ^ 2)) = q)
      (hb : 300 < q) (hq : q.Prime) (hq4 : q % 4 = 1)
      (hc : q.Coprime s) (hk : 5 ≤ k) (hk4 : k % 4 = 1) :
      sigma (s ^ 2) ≠ q ^ k * (2 * s ^ 2 % (2 * s ^ 2 - sigma (s ^ 2))) := by
    intro he
    apply h q k s hb hq hq4 hk hk4 hs hc
    rw [mul_assoc 2, mul_left_comm 2]
    exact rebuild hq.one_lt hy hquot he
  constructor
  · intro s hs x y d q r k hy _ _ hb hq hq4 hc hk hk4 _ _ _ _ _
    exact aux s q k hs hy rfl hb hq hq4 hc hk hk4
  · intro s hs x y d q r k hy _ _ hb hq hq4 hc hk hk4 _ _ U _ _ _ _
    exact aux s q k hs hy rfl hb hq hq4 hc hk hk4

theorem main : H1 → H2 → OMA.R_oeis_a388020_R2_H2_R1.H2 := by
  intro h1 h2 q k s hb hq hq4 hk hk4 hs hc he
  let x := 2 * s ^ 2
  let y := sigma (s ^ 2)
  let d := x - y
  let r := x % d
  have hx : 0 < x := by
    have := hs.pos
    unfold x
    positivity
  rw [mul_assoc 2, mul_left_comm 2] at he
  obtain ⟨hy, hqeq, hr, hkeq, hpow, hmul, hgcd⟩ :=
    recover (x := x) (y := y) hq (by omega : 2 ≤ k) hx he
  have hd := forced_half (s := s) hq4 hk4 hmul
  have hf := middle_factor (s := s) (q := q) hk4 hmul
  by_cases hall : ∀ p ∈ s.primeFactors, IsSquare (p : ZMod q)
  · have h8 := mod_eight hq hq4 hs.pos hd hall
    have hex : ∀ p : ℕ, p.Prime → p ∣ q ^ ((k + 1) / 2) + 1 → p % 4 ≠ 3 := by
      intro p hp hpq hp3
      obtain ⟨hps, hns⟩ := forced_nonsquare hq hq4 hp hp3 hpq hf
      exact hns (hall p (Nat.mem_primeFactors.mpr ⟨hp, hps, hs.pos.ne'⟩))
    have h := h1 s hs
    dsimp only at h
    change x / d = q at hqeq
    change Nat.log q (y / r) = k at hkeq
    unfold d x y at hqeq
    unfold r d x y at hkeq
    rw [hqeq, hkeq] at h
    exact h hy hr hgcd hb hq hq4 hc hk hk4 hd hf h8 hex hall hpow
  · let U := s.primeFactors.filter fun p : ℕ => ¬ IsSquare (p : ZMod q)
    have hne : U.Nonempty := by
      push Not at hall
      obtain ⟨p, hp, hns⟩ := hall
      exact ⟨p, mem_filter.mpr ⟨hp, hns⟩⟩
    have hp := nonresidue_product (s := s) hq hs.pos hpow
    have hlo := product_lower (U := U) hs hr hne (filter_subset _ _) hp
    have hsq := square_contributor (s := s) hq (by omega : 0 < k) hs.pos hpow
    have h := h2 s hs
    dsimp only at h
    change x / d = q at hqeq
    change Nat.log q (y / r) = k at hkeq
    unfold d x y at hqeq
    unfold r d x y at hkeq
    rw [hqeq, hkeq] at h
    exact h hy hr hgcd hb hq hq4 hc hk hk4 hd hf hne hsq hlo hp hpow

end OMA.R_oeis_a388020_R2_H2_R1_H2_R1
