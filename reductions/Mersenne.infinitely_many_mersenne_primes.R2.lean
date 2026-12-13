import FormalConjectures.Wikipedia.Mersenne
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# A sieve on multiplicative orders of two

For each odd prime p, inspect the primes q for which two has order p.
Sift out p if such a q occurs below or at the cube root of 2^p - 1.
A composite survivor has exactly two prime factors, one in each of the
classes 1 and 7 modulo 8. Conversely, two large primes in opposite classes
with the same order p account for a composite survivor precisely when
their product exceeds half of 2^p - 1. This last cutoff prevents counting
pairs whose product is a proper divisor.

The counting identity below is unconditional. The two estimates on orders
are open inputs. The constants leave a gap of L/4 up to exponent 2^L.
-/

namespace OMA.R_Mersenne_infinitely_many_mersenne_primes_R2

open Finset
open scoped Classical

private lemma residue {p : ℕ} (h : 3 ≤ p) :
    2 ≤ mersenne p ∧ mersenne p % 8 = 7 := by
  have hd : 8 ∣ 2 ^ p := Nat.pow_dvd_pow 2 h
  have hl : 8 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) h
  unfold mersenne
  omega

private lemma order_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    orderOf (2 : ZMod q) = p ↔ q ∣ mersenne p := by
  let : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.natCast_eq_zero_iff, mersenne, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
  constructor
  · intro he
    rw [← he, pow_orderOf_eq_one]
  · intro hpow
    apply ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
    intro he
    have h : (1 : ZMod q) + 1 = 1 + 0 := by
      rw [one_add_one_eq_two, add_zero]
      exact orderOf_eq_one_iff.mp he
    exact one_ne_zero (add_left_cancel h)

private lemma classes {p q : ℕ} (hp : p.Prime) (h : 3 ≤ p) (hq : q.Prime)
    (hd : q ∣ mersenne p) : q % 8 = 1 ∨ q % 8 = 7 := by
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := (residue h).2
    omega
  have hpow : (2 : ZMod q) ^ p = 1 := by
    rw [← (order_iff hp hq).mpr hd, pow_orderOf_eq_one]
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = p + 1 by omega, pow_succ, hpow, one_mul]

/-- After taking out the least prime factor, a composite cofactor would
supply two more factors at least as large as the first one. -/
private lemma split {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) (hs : n < n.minFac ^ 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q * r = n := by
  let q := n.minFac
  let r := n / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have he : q * r = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hr : 2 ≤ r := hq.two_le.trans (Nat.minFac_le_div (by omega) hc)
  refine ⟨q, r, hq, ?_, he⟩
  by_contra hrc
  have hd : r.minFac ∣ n := (Nat.minFac_dvd r).trans ⟨q, by rw [mul_comm, he]⟩
  have hle : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hd
  have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hrc)
  apply hs.not_ge
  calc
    q ^ 3 = q * q ^ 2 := by ring
    _ ≤ q * r := Nat.mul_le_mul_left _ hsq
    _ = n := he

theorem paired_iff {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) :
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 8 = 1 ∧ r % 8 = 7 ∧
    orderOf (2 : ZMod q) = p ∧ orderOf (2 : ZMod r) = p ∧
    mersenne p < q ^ 3 ∧ mersenne p < r ^ 3 ∧ mersenne p < 2 * (q * r)) ↔
    (∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → mersenne p < q ^ 3) ∧ ¬ (mersenne p).Prime := by
  constructor
  · rintro ⟨q, r, hq, hr, hq', hr', oq, or', sq, sr, hsize⟩
    have hc := (Nat.coprime_primes hq hr).mpr (by omega)
    have hd := hc.mul_dvd_of_dvd_of_dvd ((order_iff hp hq).mp oq) ((order_iff hp hr).mp or')
    have hl := (residue h).1
    have he := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd hsize
    constructor
    · intro t ht ot
      have dt := (order_iff hp ht).mp ot
      rw [he] at dt
      rcases ht.dvd_mul.mp dt with d | d
      · rwa [((Nat.dvd_prime hq).mp d).resolve_left ht.ne_one]
      · rwa [((Nat.dvd_prime hr).mp d).resolve_left ht.ne_one]
    · rw [he]
      exact Nat.not_prime_mul hq.ne_one hr.ne_one
  · rintro ⟨hs, hc⟩
    obtain ⟨hl, hm⟩ := residue h
    have hmin := Nat.minFac_prime (show mersenne p ≠ 1 by omega)
    obtain ⟨q, r, hq, hr, he⟩ := split hl hc
      (hs _ hmin ((order_iff hp hmin).mpr (Nat.minFac_dvd _)))
    have dq : q ∣ mersenne p := ⟨r, he.symm⟩
    have dr : r ∣ mersenne p := ⟨q, by rw [mul_comm, he]⟩
    have oq := (order_iff hp hq).mpr dq
    have or' := (order_iff hp hr).mpr dr
    have sq := hs q hq oq
    have sr := hs r hr or'
    have hop : q % 8 = 1 ∧ r % 8 = 7 ∨ q % 8 = 7 ∧ r % 8 = 1 := by
      rw [← he, Nat.mul_mod] at hm
      rcases classes hp h hq dq with hq' | hq' <;>
        rcases classes hp h hr dr with hr' | hr' <;> rw [hq', hr'] at hm <;> omega
    rcases hop with ⟨hq', hr'⟩ | ⟨hq', hr'⟩
    · exact ⟨q, r, hq, hr, hq', hr', oq, or', sq, sr, by omega⟩
    · exact ⟨r, q, hr, hq, hr', hq', or', oq, sr, sq, by rw [mul_comm r q]; omega⟩

private lemma prime_sifted {p : ℕ} (hp : p.Prime) (hm : (mersenne p).Prime) :
    ∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → mersenne p < q ^ 3 := by
  intro q hq ho
  have he := ((Nat.dvd_prime hm).mp ((order_iff hp hq).mp ho)).resolve_left hq.ne_one
  rw [he]
  exact lt_self_pow₀ hm.one_lt (by decide)

/-- Subtracting the count of paired orders loses exactly the composite survivors. -/
theorem count (L : ℕ) :
    let indices := ((Icc 3 (2 ^ L)).filter Nat.Prime)
    let Sifted (p : ℕ) : Prop :=
      ∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → mersenne p < q ^ 3
    let Paired (p : ℕ) : Prop :=
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 8 = 1 ∧ r % 8 = 7 ∧
          orderOf (2 : ZMod q) = p ∧ orderOf (2 : ZMod r) = p ∧
          mersenne p < q ^ 3 ∧ mersenne p < r ^ 3 ∧ mersenne p < 2 * (q * r)
    (indices.filter (fun p => (mersenne p).Prime)).card +
      (indices.filter Paired).card = (indices.filter Sifted).card := by
  intro indices Sifted Paired
  let A := indices.filter Sifted
  have clean : A.filter (fun p => (mersenne p).Prime) =
      indices.filter (fun p => (mersenne p).Prime) := by
    ext p
    simp only [A, indices, mem_filter]
    exact ⟨fun ⟨⟨hi, _⟩, hm⟩ => ⟨hi, hm⟩,
      fun ⟨hi, hm⟩ => ⟨⟨hi, prime_sifted hi.2 hm⟩, hm⟩⟩
  have rest : A.filter (fun p => ¬ (mersenne p).Prime) = indices.filter Paired := by
    ext p
    simp only [A, indices, mem_filter, mem_Icc]
    exact ⟨fun ⟨⟨hi, hs⟩, hc⟩ => ⟨hi, (paired_iff hi.2 hi.1.1).mpr ⟨hs, hc⟩⟩,
      fun ⟨hi, hpair⟩ =>
        let hx := (paired_iff hi.2 hi.1.1).mp hpair
        ⟨⟨hi, hx.1⟩, hx.2⟩⟩
  rw [← clean, ← rest]
  exact card_filter_add_card_filter_not _

/-- A lower bound for the number of orders left after sifting, along a subsequence. -/
def H1 : Prop :=
  let Sifted (p : ℕ) : Prop :=
    ∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → mersenne p < q ^ 3
  ∀ B : ℕ, ∃ L ≥ B, 3 * L ≤ 2 * (((Icc 3 (2 ^ L)).filter Nat.Prime).filter Sifted).card

/-- An eventual upper bound on the number of distinct orders from the large pairs. -/
def H2 : Prop :=
  let Paired (p : ℕ) : Prop :=
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 8 = 1 ∧ r % 8 = 7 ∧
        orderOf (2 : ZMod q) = p ∧ orderOf (2 : ZMod r) = p ∧
        mersenne p < q ^ 3 ∧ mersenne p < r ^ 3 ∧ mersenne p < 2 * (q * r)
  ∃ B : ℕ, ∀ L ≥ B, 4 * (((Icc 3 (2 ^ L)).filter Nat.Prime).filter Paired).card ≤ 5 * L

theorem main : H1 → H2 → type_of% @Mersenne.infinitely_many_mersenne_primes := by
  intro lower upper
  obtain ⟨B, bound⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨L, hL, hs⟩ := lower (max B (4 * (N + 2)))
  have hp := bound L (by omega)
  have hc := count L
  dsimp only at hc
  let T := ((Icc 3 (2 ^ L)).filter Nat.Prime).filter (fun p => (mersenne p).Prime)
  have hbig : N + 1 < T.card := by unfold T; omega
  by_contra! small
  have sub : T ⊆ Iic N := by
    intro p h
    have hm := (mem_filter.mp h).2
    exact mem_Iic.mpr (small p hm)
  have hle := card_le_card sub
  rw [Nat.card_Iic] at hle
  omega

end OMA.R_Mersenne_infinitely_many_mersenne_primes_R2
