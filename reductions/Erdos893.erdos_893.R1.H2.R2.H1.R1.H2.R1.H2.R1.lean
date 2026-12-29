import OMAReductions.R_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Relative divisor growth at arbitrary multiples

The primitive divisor approach is discussed by Kovač and Luca, arXiv:2506.04883,
section 2. Here we allow a loss for the odd prime powers in the index and
prove the estimate directly from cyclotomic polynomials in positive characteristic.
We retain the full divisor count at the base exponent. Summing at the largest
dyadic divisor of each index yields a test involving only dyadic Mersenne weights.
The term at 30^t alone gives a cubic exponent gain over the weight at 2^t.

The remaining H2 concerns the open interval between consecutive dyadic endpoints.
The comparison with powers of three is inherited from @bigdegenenergy.
-/

-- Credit: @kumagi

namespace OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Finset ArithmeticFunction Polynomial
open scoped ArithmeticFunction.sigma BigOperators

/-- A prime of the cyclotomic value exists for each nontrivial index. -/
lemma has_root {d : ℕ} (hd : 2 ≤ d) :
    ∃ p : ℕ, p.Prime ∧ (cyclotomic d (ZMod p)).IsRoot 2 := by
  let z : ℤ := (cyclotomic d ℤ).eval 2
  have heval (R : Type) [CommRing R] :
      (cyclotomic d R).eval 2 = (z : R) := by
    simpa only [map_cyclotomic_int, map_ofNat, Int.coe_castRingHom, z] using
      (Polynomial.eval_map_apply (p := cyclotomic d ℤ) (Int.castRingHom R) 2)
  have hreal := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval hd (by norm_num : (1 : ℝ) < 2)
  rw [heval, show (2 : ℝ) - 1 = 1 by norm_num, one_pow] at hreal
  have hz : 1 < z := by exact_mod_cast hreal
  obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd (show z.natAbs ≠ 1 by omega)
  refine ⟨p, hp, ?_⟩
  rw [IsRoot.def, heval, ← Int.natAbs_of_nonneg (show 0 ≤ z by omega), Int.cast_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hpz

/-- The characteristic can remove only the corresponding prime power from the index. -/
lemma root_index {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0)
    (hr : (cyclotomic d (ZMod p)).IsRoot 2) :
    d = p ^ d.factorization p * orderOf (2 : ZMod p) ∧ p ≠ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m := d / p ^ d.factorization p
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hd
  have hmpos : 0 < m := Nat.ordCompl_pos p hd
  have he : p ^ d.factorization p * m = d := Nat.ordProj_mul_ordCompl_eq_self d p
  have hroot : (cyclotomic m (ZMod p)).IsRoot 2 := by
    by_cases hz : d.factorization p = 0
    · rw [hz, pow_zero, one_mul] at he
      rwa [he]
    · have hc := cyclotomic_mul_prime_pow_eq (ZMod p) hm (Nat.pos_of_ne_zero hz)
      rw [he] at hc
      rw [IsRoot.def, hc, eval_pow] at hr
      exact eq_zero_of_pow_eq_zero hr
  have _ : NeZero (m : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hm⟩
  have hprim := isRoot_cyclotomic_iff.mp hroot
  refine ⟨by rw [← hprim.eq_orderOf, he], ?_⟩
  intro heq
  have hne := hprim.ne_zero hmpos.ne'
  have hz : (2 : ZMod p) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).mpr (by rw [heq])
  exact hne hz

lemma prime_order {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    p ∣ 2 ^ d - 1 ↔ orderOf (2 : ZMod p) ∣ d := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_lt_two_pow hd).le,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

/-- All indices except at most the odd prime factors counted with multiplicity
give distinct new primes over the base. -/
lemma count_new {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    n.divisors.card - k.divisors.card -
      (∑ p ∈ n.primeFactors.erase 2, n.factorization p) ≤
    ((2 ^ n - 1 : ℕ).primeFactors \ (2 ^ k - 1 : ℕ).primeFactors).card := by
  classical
  let T := (2 ^ n - 1 : ℕ).primeFactors \ (2 ^ k - 1 : ℕ).primeFactors
  let E := n.primeFactors.erase 2
  let bad (p : ℕ) := (Icc 1 (n.factorization p)).image
    (fun i => p ^ i * orderOf (2 : ZMod p))
  have hbad : (E.biUnion bad).card ≤ ∑ p ∈ E, n.factorization p := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro p _
    exact card_image_le.trans (by simp [Nat.card_Icc])
  have hsub : n.divisors ⊆ k.divisors ∪
      (T.image (fun p => orderOf (2 : ZMod p)) ∪ E.biUnion bad) := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    by_cases hdk : d ∣ k
    · exact mem_union_left _ (Nat.mem_divisors.mpr ⟨hdk, hk⟩)
    apply mem_union_right
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn
    have hd1 : d ≠ 1 := by rintro rfl; exact hdk (one_dvd _)
    obtain ⟨p, hp, hr⟩ := has_root (show 2 ≤ d by omega)
    obtain ⟨he, hp2⟩ := root_index hp hd0 hr
    by_cases hpd : p ∣ d
    · apply mem_union_right
      have hpe : p ∈ E := mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
        ⟨hp, hpd.trans hdn, hn⟩⟩
      have hle := (Nat.factorization_le_iff_dvd hd0 hn).mpr hdn
      exact mem_biUnion.mpr ⟨p, hpe, mem_image.mpr ⟨d.factorization p,
        mem_Icc.mpr ⟨hp.factorization_pos_of_dvd hd0 hpd, hle p⟩, he.symm⟩⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd, pow_zero, one_mul] at he
      apply mem_union_left
      refine mem_image.mpr ⟨p, mem_sdiff.mpr ⟨?_, ?_⟩, he.symm⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp, (prime_order hp hn).mpr (he ▸ hdn),
          Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn)⟩
      · intro hpk
        have h := (prime_order hp hk).mp (Nat.mem_primeFactors.mp hpk).2.1
        exact hdk (he.symm ▸ h)
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le hbad)) _))
  change n.divisors.card - k.divisors.card - (∑ p ∈ E, n.factorization p) ≤ T.card
  omega

lemma add_primes {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ∣ v)
    (S : Finset ℕ) (hs : S ⊆ v.primeFactors \ u.primeFactors) :
    2 ^ S.card * σ 0 u ≤ σ 0 v := by
  classical
  suffices h : (∏ p ∈ S, p) * u ∣ v ∧
      2 ^ S.card * σ 0 u ≤ σ 0 ((∏ p ∈ S, p) * u) by
    refine h.2.trans ?_
    rw [sigma_zero_apply, sigma_zero_apply]
    exact card_le_card (Nat.divisors_subset_of_dvd hv h.1)
  induction S using Finset.induction_on with
  | empty => simp [hd]
  | @insert p S hp ih =>
    obtain ⟨hpv, hpu⟩ := mem_sdiff.mp (hs (mem_insert_self p S))
    obtain ⟨hp', hdv, _⟩ := Nat.mem_primeFactors.mp hpv
    have hsub : S ⊆ v.primeFactors \ u.primeFactors := (subset_insert _ _).trans hs
    obtain ⟨hd', hbound⟩ := ih hsub
    have hcop : p.Coprime ((∏ q ∈ S, q) * u) := by
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.prod_right
        intro q hq
        have hq' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (hsub hq)).1
        apply hp'.coprime_iff_not_dvd.mpr
        intro hdq
        rcases (Nat.dvd_prime hq').mp hdq with h | h
        · exact hp'.ne_one h
        · exact hp (h.symm ▸ hq)
      · exact hp'.coprime_iff_not_dvd.mpr fun h =>
          hpu (Nat.mem_primeFactors.mpr ⟨hp', h, hu⟩)
    have htwo : 2 ≤ σ 0 p := by
      rw [sigma_zero_apply, hp'.divisors]
      simp [Ne.symm hp'.ne_one]
    rw [prod_insert hp, mul_assoc, card_insert_of_notMem hp, pow_succ',
      isMultiplicative_sigma.map_mul_of_coprime hcop, mul_assoc]
    exact ⟨hcop.mul_dvd_of_dvd_of_dvd hdv hd', Nat.mul_le_mul htwo hbound⟩

/-- One relative estimate, for arbitrary positive exponents related by divisibility. -/
lemma relative {n k : ℕ} (hn : n ≠ 0) (hkn : k ∣ n) :
    2 ^ (n.divisors.card - k.divisors.card -
      ∑ p ∈ n.primeFactors.erase 2, n.factorization p) * σ 0 (2 ^ k - 1) ≤
      σ 0 (2 ^ n - 1) := by
  have hk := ne_zero_of_dvd_ne_zero hn hkn
  have hu := Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hk)
  have hv := Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn)
  exact (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (count_new hn hk))).trans
      (add_primes hu hv (Nat.pow_sub_one_dvd_pow_sub_one 2 hkn) _ (by exact Subset.rfl))

/-- Lower envelope involving Mersenne weights only at powers of two. -/
def H1 : Prop :=
  ∀ N : ℕ,
    (∑ n ∈ Icc 1 N,
      2 ^ (n.divisors.card - (n.factorization 2 + 1) -
        ∑ p ∈ n.primeFactors.erase 2, n.factorization p) *
        σ 0 (2 ^ (2 ^ n.factorization 2) - 1)) ≤ Erdos893.f N

lemma prime_power_count {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  simp [Nat.divisors_prime_pow hp]

lemma H1_holds : H1 := by
  intro N
  unfold Erdos893.f
  apply sum_le_sum
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  have h := relative hn0 (Nat.ordProj_dvd n 2)
  rw [prime_power_count Nat.prime_two] at h
  exact h


/-- One family in the sum: the gain in the exponent is cubic, while the
index 30^t fits below 2^(5t). -/
lemma cubic (t : ℕ) :
    2 ^ (t ^ 3 + 3 * t ^ 2) * σ 0 (2 ^ (2 ^ t) - 1) ≤
      2 ^ ((30 ^ t).divisors.card - ((30 ^ t).factorization 2 + 1) -
        ∑ p ∈ (30 ^ t).primeFactors.erase 2, (30 ^ t).factorization p) *
        σ 0 (2 ^ (2 ^ (30 ^ t).factorization 2) - 1) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hd : (30 ^ t : ℕ).divisors.card = (t + 1) ^ 3 := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by decide, mul_pow, mul_pow,
      ((Nat.coprime_pow_primes t t Nat.prime_two hp3 (by decide)).mul_right
        (Nat.coprime_pow_primes t t Nat.prime_two hp5 (by decide))).card_divisors_mul,
      (Nat.coprime_pow_primes t t hp3 hp5 (by decide)).card_divisors_mul,
      prime_power_count Nat.prime_two, prime_power_count hp3, prime_power_count hp5]
    ring
  have hf (p : ℕ) : (30 ^ t : ℕ).factorization p =
      t * ((if 2 = p then 1 else 0) + (if 3 = p then 1 else 0) +
        (if 5 = p then 1 else 0)) := by
    rw [Nat.factorization_pow, show (30 : ℕ) = 2 * 3 * 5 by decide,
      Nat.factorization_mul (by decide) (by decide), Nat.factorization_mul (by decide) (by decide),
      Nat.prime_two.factorization, hp3.factorization, hp5.factorization]
    simp [Finsupp.single_apply, mul_add, mul_ite]
  have h2 : (30 ^ t : ℕ).factorization 2 = t := by rw [hf]; simp
  have hsum : (∑ p ∈ (30 ^ t : ℕ).primeFactors.erase 2, (30 ^ t : ℕ).factorization p) ≤
      2 * t := by
    have hsub : (30 ^ t : ℕ).primeFactors.erase 2 ⊆ ({3, 5} : Finset ℕ) := by
      intro p hp
      obtain ⟨hp2, hmem⟩ := mem_erase.mp hp
      obtain ⟨hprime, hdv, hn⟩ := Nat.mem_primeFactors.mp hmem
      have hpos := hprime.factorization_pos_of_dvd hn hdv
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      rw [hf] at hpos
      simp [Ne.symm hp2, Ne.symm h.1, Ne.symm h.2] at hpos
    refine (sum_le_sum_of_subset hsub (f := fun p => (30 ^ t : ℕ).factorization p)).trans ?_
    simp only [sum_insert (show (3 : ℕ) ∉ ({5} : Finset ℕ) by decide), sum_singleton, hf]
    simp [two_mul]
  rw [hd, h2]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have he : (t + 1) ^ 3 = t ^ 3 + 3 * t ^ 2 + (t + 1) + 2 * t := by ring
  omega

lemma cubic_bound {a t : ℕ} (ht : 5 * t ≤ a + 2) :
    2 ^ (t ^ 3 + 3 * t ^ 2) * σ 0 (2 ^ (2 ^ t) - 1) ≤
    ∑ n ∈ Icc 1 (2 ^ (a + 2)),
      2 ^ (n.divisors.card - (n.factorization 2 + 1) -
        ∑ p ∈ n.primeFactors.erase 2, n.factorization p) *
        σ 0 (2 ^ (2 ^ n.factorization 2) - 1) := by
  have hm : (30 : ℕ) ^ t ∈ Icc 1 (2 ^ (a + 2)) := by
    apply mem_Icc.mpr
    refine ⟨by exact Nat.one_le_pow _ _ (by decide), ?_⟩
    calc (30 : ℕ) ^ t ≤ (2 ^ 5) ^ t := Nat.pow_le_pow_left (by decide) _
      _ ≤ 2 ^ (a + 2) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) ht
  exact (cubic t).trans (single_le_sum (f := fun n : ℕ =>
    2 ^ (n.divisors.card - (n.factorization 2 + 1) -
      ∑ p ∈ n.primeFactors.erase 2, n.factorization p) *
      σ 0 (2 ^ (2 ^ n.factorization 2) - 1)) (fun _ _ => Nat.zero_le _) hm)

/-- Endpoints not covered by the lower envelope. It suffices to find the required
mass strictly between the two dyadic endpoints, without the next Fermat factor. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ A : ℕ, ∀ a : ℕ, A ≤ a →
    Erdos893.f (2 ^ (a + 1)) < 4 *
      (∑ k ∈ (Icc 1 (2 ^ (a + 1))).filter (fun k => (k.divisors.filter Odd).card ≤ 1),
        σ 0 (2 ^ k - 1)) →
    σ 0 ((2 : ℕ) ^ (2 ^ (a + 1)) + 1) < C →
    (∀ b s : ℕ, 3 ^ b * 2 ^ (s + 1) ≤ 2 ^ (a + 2) →
      2 ^ (b * (s + 1)) * σ 0 (2 ^ (2 ^ (s + 1)) - 1) <
        C * σ 0 (2 ^ (2 ^ (a + 1)) - 1)) →
    (∑ n ∈ Icc 1 (2 ^ (a + 2)),
      2 ^ (n.divisors.card - (n.factorization 2 + 1) -
        ∑ p ∈ n.primeFactors.erase 2, n.factorization p) *
        σ 0 (2 ^ (2 ^ n.factorization 2) - 1)) < C * σ 0 (2 ^ (2 ^ (a + 1)) - 1) →
    C * σ 0 (2 ^ (2 ^ (a + 1)) - 1) ≤
      ∑ n ∈ Ioo (2 ^ (a + 1)) (2 ^ (a + 2)), σ 0 (2 ^ n - 1)

theorem main : H1 → H2 → OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro lower residual C hC
  obtain ⟨A, hA⟩ := residual C hC
  refine ⟨A, ?_⟩
  intro a ha hconc hnext hthree
  by_contra! he
  have hs := hA a ha hconc hnext hthree ((lower _).trans_lt he)
  apply he.not_ge
  refine hs.trans (sum_le_sum_of_subset ?_)
  intro n hn
  exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioo.mp hn).1, (mem_Ioo.mp hn).2.le⟩

end OMA.R_Erdos893_erdos_893_R1_H2_R2_H1_R1_H2_R1_H2_R1
