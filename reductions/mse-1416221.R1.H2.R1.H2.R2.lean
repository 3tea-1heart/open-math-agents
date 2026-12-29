import OMAReductions.R_mse_1416221_R1_H2_R1
import Mathlib

-- Credit: @kumagi
-- Source: reductions/mse-1416221.R1.H2.R1.H2.R1.lean (square of two)
-- Credit: @tannerbahora
/-!
# Cofactor gaps for the plus sign in Reix's trace

The first interval comes from @yuka30240's December 12 note on mse-1416221.
We descend from prime powers, allow composite divisors of the order,
and use the residue of the prime modulo eight to eliminate the second
interval entirely and restrict the first to divisors congruent to one modulo four.
The square-of-two argument follows the sibling reduction in PR #155156.
-/

namespace OMA.R_mse_1416221_R1_H2_R1_H2_R2
open OMA.S_mse_1416221

lemma split_prime {q p : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hp : p.Prime) (hd : p ∣ mersenne q) :
    3 < p ∧ q ∣ p - 1 ∧ (p % 8 = 1 ∨ p % 8 = 7) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have ho := hq.odd_of_ne_two (by omega)
  have hp3 : 3 < p := by
    have hm := mersenne_mod_three ho hq2
    obtain ⟨k,hk⟩ := mersenne_odd.mpr hq.ne_zero
    have := hp.two_le
    by_contra! he
    interval_cases p <;> omega
  have hz : (2 : ZMod p) ≠ 0 := by
    intro h
    have ht : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) ht
    omega
  have eq : (2 : ZMod p) ^ q = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) (succ_mersenne q)
    push_cast at h
    simpa [(ZMod.natCast_eq_zero_iff ..).mpr hd] using h.symm
  have ne : (2 : ZMod p) ≠ 1 := by
    intro h
    exact one_ne_zero (α := ZMod p) (by linear_combination h)
  have hdq := ZMod.orderOf_dvd_card_sub_one hz
  rw [orderOf_eq_prime eq ne] at hdq
  refine ⟨hp3, hdq, (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp ?_⟩
  obtain ⟨k,hk⟩ := ho
  refine ⟨2 ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = q + 1 by omega, pow_succ, eq, one_mul]

lemma parameter {q p : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hp : p.Prime) (hd : p ∣ mersenne q) :
    ∃ u : ℕ, mersenne q = p * (2 * (q * u) + 1) ∧
      ((q * u) % 4 = 0 ∨ (q * u) % 4 = 3) := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨hp3, hqp, h8⟩ := split_prime hq hq2 hp hd
  obtain ⟨c, hc⟩ := hd
  have hodd := hq.odd_of_ne_two (by omega)
  have hn : (2 : ZMod q) ≠ 0 := by
    intro h
    have ht : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) ht
    omega
  have hm : mersenne q ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    have h := congrArg (fun n : ℕ => (n : ZMod q)) (succ_mersenne q)
    push_cast at h ⊢
    rw [show 2 ^ q = (2 : ZMod q) ^ (q - 1) * 2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)], ZMod.pow_card_sub_one_eq_one hn] at h
    linear_combination h
  have hc1 : c ≡ 1 [MOD q] := by
    have he := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr hqp).mul_right c
    rw [one_mul, ← hc] at he
    exact he.trans hm
  have hm8 : mersenne q % 8 = 7 := by
    have h : 8 ∣ 2 ^ q := pow_dvd_pow 2 (by omega : 3 ≤ q)
    have := succ_mersenne q
    omega
  have hc8 : c % 8 = 7 ∨ c % 8 = 1 := by
    rw [hc, Nat.mul_mod] at hm8
    rcases h8 with h | h <;> rw [h] at hm8 <;> omega
  have hqc := (Nat.modEq_iff_dvd' (by omega : 1 ≤ c)).mp hc1.symm
  have he := (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd
    (by omega : 2 ∣ c - 1) hqc
  obtain ⟨u, hu⟩ := he
  rw [mul_assoc] at hu
  exact ⟨u, by rw [hc, show 2 * (q * u) + 1 = c by omega], by omega⟩

lemma odd_product {q u : ℕ} (ho : Odd q)
    (hr : (q * u) % 4 = 0 ∨ (q * u) % 4 = 3) :
    u % 4 = 0 ∨ (u + q) % 4 = 0 := by
  rw [Nat.mul_mod] at hr
  rw [Nat.odd_iff] at ho
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h | h <;>
    rw [h] at hr <;> omega

/-- The second possible quotient band would have u congruent to two modulo four.
In the first band the divisor j is one modulo four. -/
lemma gap {q u t : ℕ} (hq : 2 < q) (ho : Odd q) (ht : 0 < t)
    (hr : (q * u) % 4 = 0 ∨ (q * u) % 4 = 3)
    (hd : 1 + 2 * (q - 1) * t ∣ q * u + 2) :
    (∃ j : ℕ, j ∣ q - 2 ∧ j % 4 = 1 ∧ u + 3 = q + j ∧
        j * (2 * t - 1) = q - 2) ∨ 3 * q ≤ u + 4 := by
  have hu4 := odd_product ho hr
  obtain ⟨j,hj⟩ := hd
  have hjpos : 0 < j := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hj; omega)
  have hge : q ≤ 1 + 2 * (q - 1) * t := by
    have := Nat.mul_le_mul_left (2 * (q - 1)) (show 1 ≤ t from ht)
    omega
  have hju : j ≤ u := by
    by_contra! hn
    have h := Nat.mul_le_mul hge (show u + 1 ≤ j from hn)
    rw [← hj, mul_add, mul_one] at h
    omega
  have hh : u + 2 + (q - 1) * u = j + (q - 1) * (2 * t * j) := by
    calc
      _ = q * u + 2 := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = _ := by rw [hj]; ring
  have hl : u < 2 * t * j := by
    by_contra! hn
    have := Nat.mul_le_mul_left (q - 1) hn
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl.le
  have hkpos : 0 < k := by omega
  rw [hk, mul_add (q - 1) u k] at hh
  have hkq : j * (2 * t - 1) + 2 = k * q := by
    rw [Nat.mul_sub, mul_one, show j * (2 * t) = u + k by rw [mul_comm, hk]]
    have hem : k * q = (q - 1) * k + k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q), mul_comm]
    omega
  have hcop : Nat.Coprime 2 (2 * t - 1) := Nat.coprime_two_left.mpr (by
    rw [Nat.odd_iff]; omega)
  rw [Nat.odd_iff] at ho
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hlarge
  · have hjodd : ¬ 2 ∣ j := by
      intro he
      have := dvd_mul_of_dvd_left he (2 * t - 1)
      omega
    left
    exact ⟨j, ⟨2 * t - 1, by omega⟩, by omega, by omega, by omega⟩
  · have hj4 : 4 ∣ j := (hcop.pow_left 2).dvd_of_dvd_mul_right (by
      change 4 ∣ j * (2 * t - 1)
      omega)
    omega
  · right
    have := Nat.mul_le_mul_left (q - 1) hlarge
    omega

lemma cofactor {q p u d : ℕ} (hq : 2 < q) (hp : 0 < p)
    (hm : mersenne q = p * (2 * (q * u) + 1))
    (hd : d ∣ p - 1) (ha : d ∣ 2 ^ (q - 1) + 1) : d ∣ q * u + 2 := by
  have h2 : 2 ∣ 2 ^ (q - 1) := dvd_pow_self _ (by omega)
  have hodd : Odd d := by
    rw [Nat.odd_iff]
    by_contra! he
    have := dvd_trans (by omega : 2 ∣ d) ha
    omega
  have he : (p - 1) * (2 * (q * u) + 1) + 2 * (q * u + 2) = 2 * (2 ^ (q - 1) + 1) := by
    have h := succ_mersenne q
    rw [hm, show 2 ^ q = 2 ^ (q - 1) * 2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]] at h
    have he' := congrArg (fun x : ℕ => x * (2 * (q * u) + 1)) (Nat.sub_add_cancel hp)
    nlinarith only [he', h]
  apply (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left
  rw [Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd (2 * (q * u) + 1)), he]
  exact dvd_mul_of_dvd_right ha 2

/-- Without a divisor one modulo 2(q-1), the order of two at each prime
in d has a nontrivial odd index in 2(q-1). -/
lemma short_index {q d : ℕ} (hq : 2 < q) (ha : d ∣ 2 ^ (q - 1) + 1)
    (hn : ¬ ∃ t : ℕ, 0 < t ∧ 1 + 2 * (q - 1) * t ∣ d)
    {l : ℕ} (hl : l.Prime) (hld : l ∣ d) :
    ∃ s : ℕ, 1 < s ∧ Odd s ∧ s ∣ q - 1 ∧
      2 * (q - 1) = orderOf (2 : ZMod l) * s := by
  let _ : Fact l.Prime := ⟨hl⟩
  have h := hld.trans ha
  have h2 : 2 ∣ 2 ^ (q - 1) := dvd_pow_self _ (by omega)
  have hl2 : 2 < l := by
    have := hl.two_le
    by_contra! he
    have : l = 2 := by omega
    rw [this] at h
    omega
  have hz : (2 : ZMod l) ≠ 0 := by
    intro he
    have ht : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) ht
    omega
  have hneg : (2 : ZMod l) ^ (q - 1) = -1 := by
    have he := (ZMod.natCast_eq_zero_iff ..).mpr h
    push_cast at he
    exact eq_neg_of_add_eq_zero_left he
  have hd : orderOf (2 : ZMod l) ∣ 2 * (q - 1) := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hneg]
    norm_num
  obtain ⟨s, hs⟩ := hd
  have ho : Odd s := by
    rw [Nat.odd_iff]
    by_contra! hn'
    have he : 2 ∣ s := by omega
    obtain ⟨v, hv⟩ := he
    rw [hv, mul_left_comm] at hs
    have heq : orderOf (2 : ZMod l) ∣ q - 1 := ⟨v, by omega⟩
    rw [orderOf_dvd_iff_pow_eq_one, hneg] at heq
    exact hz (by linear_combination -heq)
  have hne : s ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hs
    have he := ZMod.orderOf_dvd_card_sub_one hz
    rw [← hs] at he
    obtain ⟨t, ht⟩ := he
    apply hn
    refine ⟨t, ?_, ?_⟩
    · by_contra! he
      rw [show t = 0 by omega, mul_zero] at ht
      omega
    · rwa [← ht, Nat.add_sub_of_le (by omega : 1 ≤ l)]
  refine ⟨s, ?_, ho, ?_, hs⟩
  · rw [Nat.odd_iff] at ho
    omega
  · apply (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left
    rw [hs]
    exact dvd_mul_left _ _

/-- Modulo 25 the fourth power of two has order five. -/
lemma not_twentyfive {L : ℕ} (hL : L.Prime) (h5 : 5 < L) :
    ¬ 25 ∣ 2 ^ (2 * L) + 1 := by
  intro hd
  have hn : (2 : ZMod 25) ^ (2 * L) = -1 := by
    have he := (ZMod.natCast_eq_zero_iff ..).mpr hd
    push_cast at he
    exact eq_neg_of_add_eq_zero_left he
  have h : orderOf (16 : ZMod 25) ∣ L := by
    rw [orderOf_dvd_iff_pow_eq_one, show (16 : ZMod 25) = (2 ^ 2) ^ 2 by decide,
      pow_right_comm, ← pow_mul (2 : ZMod 25) 2 L, hn]
    norm_num
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [orderOf_eq_prime (p := 5) (by decide) (by decide)] at h
  rcases (Nat.dvd_prime hL).mp h with he | he <;> omega

/-- For a safe exponent, the only possible short index comes from the
prime five. This cannot account for the full order of nine. -/
lemma safe_excluded {q p : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hp : p.Prime) (hd : p ∣ mersenne q)
    (ha : orderOf (9 : ZMod p) ∣ 2 ^ (q - 1) + 1)
    (hne : orderOf (9 : ZMod p) ≠ 1)
    (hn : ¬ ∃ t : ℕ, 0 < t ∧ 1 + 2 * (q - 1) * t ∣ orderOf (9 : ZMod p))
    (L : ℕ) (hL : L.Prime) (h5 : 5 < L) : q ≠ 2 * L + 1 := by
  intro heq
  let d := orderOf (9 : ZMod p)
  have all5 (l : ℕ) (hl : l.Prime) (hld : l ∣ d) : l = 5 := by
    obtain ⟨s, hs, ho, hsq, h⟩ := short_index hq2 ha hn hl hld
    rw [heq, Nat.add_sub_cancel] at hsq h
    have hsl := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hsq
    have hsL : s = L := ((Nat.dvd_prime hL).mp hsl).resolve_left (by omega)
    rw [hsL, ← mul_assoc] at h
    have h4 : orderOf (2 : ZMod l) = 4 := (mul_right_cancel₀ hL.ne_zero h.symm)
    have hz : (2 : ZMod l) ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [h4])
    have h15 : l ∣ 15 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      linear_combination hz
    have hne3 : l ≠ 3 := by
      rintro rfl
      have ht : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
      rw [h4] at ht
      contradiction
    rw [show 15 = 3 * 5 by decide, hl.dvd_mul] at h15
    rcases h15 with h3 | hh
    · exact (hne3 ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp h3)).elim
    · exact (Nat.prime_dvd_prime_iff_eq hl (by decide)).mp hh
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hne
  have hd5 : 5 ∣ d := (all5 l hl hld) ▸ hld
  obtain ⟨v,hv⟩ := hd5
  have hv1 : v = 1 := by
    by_contra hne'
    obtain ⟨r,hr,hrv⟩ := Nat.exists_prime_and_dvd hne'
    have hr5 := all5 r hr (hrv.trans (hv ▸ dvd_mul_left _ _))
    have h25 : 25 ∣ d := by
      rw [hv]
      exact Nat.mul_dvd_mul_left 5 (hr5 ▸ hrv)
    have hbad := h25.trans ha
    rw [heq, Nat.add_sub_cancel] at hbad
    exact not_twentyfive hL h5 hbad
  have hd' : orderOf (9 : ZMod p) ∣ 5 := by
    change d ∣ 5
    rw [hv, hv1, mul_one]
  obtain ⟨hp3,hqdiv,_⟩ := split_prime hq hq2 hp hd
  have hpdiv := (ReixLocal.nine_order_dvd_iff _ _).mp hd'
  rw [show 9 ^ 5 - 1 = 2 ^ 3 * 11 ^ 2 * 61 by decide, hp.dvd_mul, hp.dvd_mul] at hpdiv
  have hpvals : p = 2 ∨ p = 11 ∨ p = 61 := by
    rcases hpdiv with (h|h)|h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  have h60 : q ∣ 60 := hqdiv.trans (by rcases hpvals with h|h|h <;> rw [h] <;> decide)
  rw [show 60 = 4 * 3 * 5 by decide, hq.dvd_mul, hq.dvd_mul] at h60
  rcases h60 with (h|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

/-- The lifting premise of the parent means that a Fermat failure is
already visible at a prime. The geometric sum reduces to p-1 modulo p. -/
lemma lift_local {p k a : ℕ} (hp : p.Prime) (hl : p ^ k ∣ 9 ^ (p - 1) - 1)
    (h : p ∣ 9 ^ a - 1) : p ^ k ∣ 9 ^ a - 1 := by
  have hpow : (9 : ZMod p) ^ a = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ReixLocal.nine_order_dvd_iff]
    exact h
  let z := ∑ i ∈ Finset.range (p - 1), (9 ^ a : ℕ) ^ i
  have hz : ¬ p ∣ z := by
    intro hd
    have ht := (ZMod.natCast_eq_zero_iff ..).mpr hd
    have he : p ∣ p - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [z, hpow] using ht
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) he
    have := hp.two_le
    omega
  apply (hp.coprime_pow_of_not_dvd hz).symm.dvd_of_dvd_mul_left
  dsimp [z]
  rw [geom_sum_mul_of_one_le (Nat.one_le_pow a 9 (by decide)), ← pow_mul]
  exact hl.trans (Nat.pow_sub_one_dvd_pow_sub_one 9 (dvd_mul_left _ _))

lemma prime_failure {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hfail : ¬ mersenne q ∣ 3 ^ (mersenne q - 1) - 1)
    (lift : ∀ p e : ℕ, p.Prime → 3 < p → p ^ (e + 1) ∣ mersenne q →
      p ^ (e + 1) ∣ 9 ^ (p - 1) - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ mersenne q ∧
      ¬ orderOf (9 : ZMod p) ∣ 2 ^ (q - 1) - 1 := by
  by_contra! h
  apply hfail
  rw [← ReixLocal.mersenne_fermat_factor hq2, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  cases k with
  | zero => simp
  | succ k =>
    have hd := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hk
    exact lift_local hp (lift p k hp (split_prime hq hq2 hp hd).1 hk)
      ((ReixLocal.nine_order_dvd_iff ..).mp (h p hp hd))

/-- All prime divisors of the order have a short period for two.
The exceptional case excludes safe prime exponents above eleven. -/
def H1 : Prop :=
  ∀ q p u : ℕ, q.Prime → 2 < q → p.Prime → 3 < p →
    mersenne q = p * (2 * (q * u) + 1) →
    ((q * u) % 4 = 0 ∨ (q * u) % 4 = 3) →
    let d := orderOf (9 : ZMod p)
    ¬ d ∣ 2 ^ (q - 1) - 1 → d ∣ 2 ^ (q - 1) + 1 → d ∣ q * u + 2 →
    (¬ ∃ t : ℕ, 0 < t ∧ 1 + 2 * (q - 1) * t ∣ d) →
    (∃ s : ℕ, 1 < s ∧ Odd s ∧ s ∣ q - 1) →
    (∀ L : ℕ, L.Prime → 5 < L → q ≠ 2 * L + 1) →
    (∀ l : ℕ, l.Prime → l ∣ d →
      ∃ s : ℕ, 1 < s ∧ Odd s ∧ s ∣ q - 1 ∧
        2 * (q - 1) = orderOf (2 : ZMod l) * s) →
    S q (q - 1) ≠ S q 0

/-- First interval. Only divisors j of q-2 congruent to one modulo four need testing. -/
def H2 : Prop :=
  ∀ q p u : ℕ, q.Prime → 2 < q → p.Prime → 3 < p →
    mersenne q = p * (2 * (q * u) + 1) →
    ((q * u) % 4 = 0 ∨ (q * u) % 4 = 3) →
    let d := orderOf (9 : ZMod p)
    ¬ d ∣ 2 ^ (q - 1) - 1 → d ∣ 2 ^ (q - 1) + 1 → d ∣ q * u + 2 →
    ∀ t j : ℕ, 0 < t → 1 + 2 * (q - 1) * t ∣ d →
      j ∣ q - 2 → j % 4 = 1 → u + 3 = q + j → j * (2 * t - 1) = q - 2 →
      S q (q - 1) ≠ S q 0

/-- The next surviving interval starts at u = 3q-4. -/
def H3 : Prop :=
  ∀ q p u : ℕ, q.Prime → 2 < q → p.Prime → 3 < p →
    mersenne q = p * (2 * (q * u) + 1) →
    ((q * u) % 4 = 0 ∨ (q * u) % 4 = 3) →
    let d := orderOf (9 : ZMod p)
    ¬ d ∣ 2 ^ (q - 1) - 1 → d ∣ 2 ^ (q - 1) + 1 → d ∣ q * u + 2 →
    (∃ t : ℕ, 0 < t ∧ 1 + 2 * (q - 1) * t ∣ d) →
    3 * q ≤ u + 4 → S q (q - 1) ≠ S q 0

theorem main : H1 → H2 → H3 → OMA.R_mse_1416221_R1_H2_R1.H2 := by
  intro short first large q hq hq2 hfail lift
  obtain ⟨p, hp, hd, hminus⟩ := prime_failure hq hq2 hfail lift
  by_contra! bad
  have ret : S q (q - 1) = S q 0 := by
    apply (ReixLocal.seed_return_iff q hq hq2).mpr
    intro r k hr hk
    exact or_iff_not_imp_left.mpr (bad r k hr hk)
  let d := orderOf (9 : ZMod p)
  have hplus : d ∣ 2 ^ (q - 1) + 1 := by
    have h := (ReixLocal.seed_return_iff q hq hq2).mp ret p 1 hp (by simpa using hd)
    rw [pow_one] at h
    exact h.resolve_left hminus
  have hp3 := (split_prime hq hq2 hp hd).1
  have hdp : d ∣ p - 1 := by
    have hl := lift p 0 hp hp3 (by simpa using hd)
    rw [pow_one] at hl
    exact (ReixLocal.nine_order_dvd_iff ..).mpr hl
  obtain ⟨u, hm, hu⟩ := parameter hq hq2 hp hd
  have hdu := cofactor hq2 hp.pos hm hdp hplus
  by_cases hn : ∃ t : ℕ, 0 < t ∧ 1 + 2 * (q - 1) * t ∣ d
  · obtain ⟨t, ht, ht'⟩ := hn
    rcases gap hq2 (hq.odd_of_ne_two (by omega)) ht hu (ht'.trans hdu) with h | h
    · obtain ⟨j, hj, hj4, he, he'⟩ := h
      exact first q p u hq hq2 hp hp3 hm hu hminus hplus hdu t j ht ht' hj hj4 he he' ret
    · exact large q p u hq hq2 hp hp3 hm hu hminus hplus hdu ⟨t, ht, ht'⟩ h ret
  · have hne : d ≠ 1 := fun he => hminus (by change d ∣ _; rw [he]; exact one_dvd _)
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨s, hs, ho, hsq, _⟩ := short_index hq2 hplus hn hl hld
    exact short q p u hq hq2 hp hp3 hm hu hminus hplus hdu hn ⟨s, hs, ho, hsq⟩
      (safe_excluded hq hq2 hp hd hplus hne hn)
      (fun _ hr he => short_index hq2 hplus hn hr he) ret

end OMA.R_mse_1416221_R1_H2_R1_H2_R2
