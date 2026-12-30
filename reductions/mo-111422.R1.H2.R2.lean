import OMAReductions.R_mo_111422_R1

-- Reduction mo-111422.R1.H2.R2 of step mo-111422.R1.H2
-- Credit: @winsid96

/-!
For odd d > 1 let B(d) count the distinct monic irreducible factors of the binary
cyclotomic polynomial Φ_d of degree p. H1 asks that the number of ordered (p−1)-tuples
of such factors of a common period, allowing repetition, be nonzero modulo p.

H2 is the finite field degree and cardinality formula specialized to this setting.
It can be proved separately using Polynomial.normalizedFactors_cyclotomic_card,
Polynomial.natDegree_of_mem_normalizedFactors_cyclotomic and order_two_iff below.

For M = 2^p − 1 the sum in H1 recovers the number of prime factors q of M with
p² ∤ q−1, counted with multiplicity. Each power of such a prime contributes one.
Two distinct prime bases force p² to divide the totient. The count is less than p,
so the congruence detects existence exactly. The nonvanishing in H1 remains open.
-/

namespace OMA.R_mo_111422_R1_H2_R2

open Finset UniqueFactorizationMonoid

/-- Nonvanishing of the moment of the binary period counts in the remaining range. -/
def H1 : Prop :=
  let B := fun p d : ℕ =>
    ((normalizedFactors (Polynomial.cyclotomic d (ZMod 2))).toFinset.filter
      (fun f => f.natDegree = p)).card
  ∀ p : ℕ, p.Prime → 200000 < p → p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ (2 ^ p - 1).Prime →
    ¬ p ∣ ∑ d ∈ ((Ioc 1 (2 ^ p - 1)).filter (fun d => ¬ 2 ∣ d)), B p d ^ (p - 1)

/-- The number of degree-p factors for each odd index d > 1. -/
def H2 : Prop :=
  let B := fun p d : ℕ =>
    ((normalizedFactors (Polynomial.cyclotomic d (ZMod 2))).toFinset.filter
      (fun f => f.natDegree = p)).card
  ∀ p d : ℕ, p.Prime → 1 < d → ¬ 2 ∣ d →
    p * B p d = if d ∣ 2 ^ p - 1 then d.totient else 0

section

/-- Any family of distinct prime powers dividing m has at most log₂ m members. -/
lemma power_bound {s : Finset ℕ} {m : ℕ} (hm : m ≠ 0)
    (hs : ∀ d ∈ s, d ∣ m ∧ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ d = q ^ e) :
    2 ^ s.card ≤ m := by
  let A := fun q : ℕ => (Icc 1 (m.factorization q)).image (fun e => q ^ e)
  have hsub : s ⊆ m.primeFactors.biUnion A := by
    intro d hd
    obtain ⟨h, q, e, hq, he, rfl⟩ := hs d hd
    exact mem_biUnion.mpr ⟨q, Nat.mem_primeFactors.mpr
      ⟨hq, (dvd_pow_self q he.ne').trans h, hm⟩, mem_image.mpr
        ⟨e, mem_Icc.mpr ⟨he, (hq.pow_dvd_iff_le_factorization hm).mp h⟩, rfl⟩⟩
  have hcard : s.card ≤ ∑ q ∈ m.primeFactors, m.factorization q := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    apply sum_le_sum
    intro q _
    exact card_image_le.trans (by simp)
  calc
    2 ^ s.card ≤ 2 ^ (∑ q ∈ m.primeFactors, m.factorization q) :=
      Nat.pow_le_pow_right (by decide) hcard
    _ = ∏ q ∈ m.primeFactors, 2 ^ m.factorization q := (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq =>
        Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hq).two_le _
    _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm

end

section

-- Adapted to composite d from the prime-modulus argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/mo-509986.R1.lean#L42-L83 (via LTS Wiki)
lemma order_two_iff {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hc : Nat.Coprime 2 d) :
    orderOf (ZMod.unitOfCoprime 2 hc) = p ↔ d ∣ 2 ^ p - 1 := by
  let u := ZMod.unitOfCoprime 2 hc
  have hpow : u ^ p = 1 ↔ d ∣ 2 ^ p - 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := p)),
      ← ZMod.natCast_eq_natCast_iff]
    rw [← Units.val_inj]
    simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
      Units.val_one, Nat.cast_pow, Nat.cast_one]
    exact eq_comm
  constructor
  · intro h
    exact hpow.mp ((orderOf_dvd_iff_pow_eq_one).mp (dvd_of_eq h))
  · intro h
    let _ : Fact p.Prime := ⟨hp⟩
    apply orderOf_eq_prime (hpow.mpr h)
    intro he
    have he' : ((2 : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
      simpa [u] using congrArg (fun x : (ZMod d)ˣ => (x : ZMod d)) he
    have hdv : d ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp he'.symm)
    exact (ne_of_gt hd) (Nat.eq_one_of_dvd_one hdv)

lemma odd_divisor {p d : ℕ} (hp : p.Prime) (hd : d ∣ 2 ^ p - 1) : ¬ 2 ∣ d := by
  intro ht
  have h := Nat.dvd_sub (dvd_pow_self 2 hp.ne_zero) (ht.trans hd)
  have ht' := Nat.one_lt_two_pow hp.ne_zero
  rw [show 2 ^ p - (2 ^ p - 1) = 1 by omega] at h
  exact (by decide : ¬ 2 ∣ 1) h

lemma prime_dvd_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) :
    p ∣ q - 1 := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr (odd_divisor hp hd)
  have h := orderOf_dvd_natCard (ZMod.unitOfCoprime 2 hc)
  rwa [(order_two_iff hp hq.one_lt hc).mpr hd, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hq] at h

end

section

/-- The divisors at which the totient loses one factor of p are precisely the powers
of primes whose predecessor fails the square divisibility test. -/
lemma classify {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hm : d ∣ 2 ^ p - 1) :
    ¬ p ^ 2 ∣ d.totient ↔
      ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ d = q ^ e ∧ ¬ p ^ 2 ∣ q - 1 := by
  constructor
  · intro hn
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hd)
    have huniq : ∀ {r : ℕ}, r.Prime → r ∣ d → r = q := by
      intro r hr hrd
      by_contra hne
      have hc := (Nat.coprime_primes hr hq).mpr hne
      apply hn
      apply dvd_trans _ (Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hrd hqd))
      rw [Nat.totient_mul hc, Nat.totient_prime hr, Nat.totient_prime hq, sq]
      exact Nat.mul_dvd_mul (prime_dvd_pred hp hr (hrd.trans hm))
        (prime_dvd_pred hp hq (hqd.trans hm))
    have he := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : d ≠ 0) huniq
    refine ⟨q, _, hq, ?_, he, fun h => hn (dvd_trans ?_ (Nat.totient_dvd_of_dvd hqd))⟩
    · by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, pow_zero] at he
      omega
    · rwa [Nat.totient_prime hq]
  · rintro ⟨q, e, hq, he, rfl, hn⟩
    have hpred := prime_dvd_pred hp hq ((dvd_pow_self q he.ne').trans hm)
    have hne : p ≠ q := by
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hpred
      exact (lt_of_le_of_lt hle (Nat.sub_lt hq.pos Nat.one_pos)).ne
    have hc := (Nat.coprime_primes hp hq).mpr hne
    rw [Nat.totient_prime_pow hq he]
    exact fun h => hn ((hc.pow 2 (e - 1)).dvd_of_dvd_mul_left h)

/-- The (p−1)-st power records just whether p does not divide the count. -/
lemma indicator {p d b : ℕ} (hp : p.Prime)
    (hb : p * b = if d ∣ 2 ^ p - 1 then d.totient else 0) :
    (b : ZMod p) ^ (p - 1) =
      if d ∣ 2 ^ p - 1 ∧ ¬ p ^ 2 ∣ d.totient then 1 else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [ZMod.pow_card_sub_one]
  simp only [ne_eq, ZMod.natCast_eq_zero_iff]
  by_cases hd : d ∣ 2 ^ p - 1
  · rw [if_pos hd] at hb
    simp only [hd, true_and, ← hb, sq, Nat.mul_dvd_mul_iff_left hp.pos]
  · rw [if_neg hd] at hb
    have hz := (Nat.mul_eq_zero.mp hb).resolve_left hp.ne_zero
    simp [hd, hz]

/-- A congruence with no cancellation. The surviving indices are powers of the
requested primes and their number is strictly smaller than p. -/
lemma moment_iff {p : ℕ} (hp : p.Prime) (B : ℕ → ℕ)
    (hB : ∀ d : ℕ, 1 < d → ¬ 2 ∣ d →
      p * B d = if d ∣ 2 ^ p - 1 then d.totient else 0) :
    (¬ p ∣ ∑ d ∈ ((Ioc 1 (2 ^ p - 1)).filter (fun d => ¬ 2 ∣ d)), B d ^ (p - 1)) ↔
      ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p - 1 ∧ ¬ p ^ 2 ∣ q - 1 := by
  let I := ((Ioc 1 (2 ^ p - 1)).filter (fun d => ¬ 2 ∣ d))
  let S := I.filter (fun d => d ∣ 2 ^ p - 1 ∧ ¬ p ^ 2 ∣ d.totient)
  have hsum : ((∑ d ∈ I, B d ^ (p - 1) : ℕ) : ZMod p) = (S.card : ZMod p) := by
    rw [Nat.cast_sum, natCast_card_filter]
    apply sum_congr rfl
    intro d hd
    obtain ⟨hm, ho⟩ := mem_filter.mp hd
    rw [Nat.cast_pow]
    exact indicator hp (hB d (mem_Ioc.mp hm).1 ho)
  have hpow : ∀ d ∈ S, d ∣ 2 ^ p - 1 ∧
      ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ d = q ^ e ∧ ¬ p ^ 2 ∣ q - 1 := by
    intro d hd
    obtain ⟨hi, hm, hn⟩ := mem_filter.mp hd
    exact ⟨hm, (classify hp (mem_Ioc.mp (mem_filter.mp hi).1).1 hm).mp hn⟩
  have hlt : S.card < p := by
    have hm := Nat.one_lt_two_pow hp.ne_zero
    have hb : 2 ^ S.card ≤ 2 ^ p - 1 := by
      apply power_bound (by omega)
      intro d hd
      obtain ⟨hdv, q, e, hq, he, heq, _⟩ := hpow d hd
      exact ⟨hdv, q, e, hq, he, heq⟩
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  rw [← ZMod.natCast_eq_zero_iff, hsum, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_eq_of_lt hlt]
  change S.card ≠ 0 ↔ _
  rw [← Nat.pos_iff_ne_zero, card_pos]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨hm, q, e, hq, he, rfl, hn⟩ := hpow d hd
    exact ⟨q, hq, (dvd_pow_self q he.ne').trans hm, hn⟩
  · rintro ⟨q, hq, hm, hn⟩
    have hpos := Nat.one_lt_two_pow hp.ne_zero
    have hi : q ∈ I := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hq.one_lt, Nat.le_of_dvd (by omega) hm⟩, odd_divisor hp hm⟩
    exact ⟨q, mem_filter.mpr ⟨hi, hm, by rwa [Nat.totient_prime hq]⟩⟩

end

theorem main : H1 → H2 → OMA.R_mo_111422_R1.H2 := by
  intro h1 h2 p hp ht hw hm
  let B := fun p d : ℕ =>
    ((normalizedFactors (Polynomial.cyclotomic d (ZMod 2))).toFinset.filter
      (fun f => f.natDegree = p)).card
  exact (moment_iff hp (B p) (fun d hd ho => h2 p d hp hd ho)).mp (h1 p hp ht hw hm)

end OMA.R_mo_111422_R1_H2_R2
