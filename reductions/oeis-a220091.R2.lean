import OMAStatements.S_oeis_a220091
import Mathlib

/-!
# A220091 by a finite certificate and an exact cube-root sieve

Credit: @retiredrats
Source: https://oeis.org/A220091 (Zhi-Wei Sun)
The finite part covers both parities through the full numerical
range reported in the entry. See also @jasondostal's larger
computational search in the problem discussion.

For the infinite part write x = n − (1 + n%2)q. Sieve x through
the cube root of n. Among the survivors the correction sum below
counts each composite exactly once. Its terms concern divisibility
by one prime at a time. The criterion theorem proves both directions,
so the unsolved inequality incurs no multiplicity loss.
-/

namespace OMA.R_oeis_a220091_R2
open Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 10000000 → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6*q-1).Prime ∧ (6*q+1).Prime ∧
      n = p+q+(n%2)*q

def H2 : Prop :=
  ∀ n : ℕ, 10000000 < n →
    ∃ k : ℕ, k^3 ≤ n ∧ n < (k+1)^3 ∧
      let x := fun q => n - (q + (n%2)*q)
      let S := (range n).filter (fun q => q.Prime ∧ (6*q-1).Prime ∧ (6*q+1).Prime ∧
        q < x q ∧ (x q).Coprime (Nat.factorial k))
      (∑ d ∈ (Ioc k n.sqrt).filter Nat.Prime,
        (S.filter fun q => d ∣ x q ∧ d^2 ≤ x q).card) < S.card

lemma rough {x k d : ℕ} (unit : x.Coprime (Nat.factorial k))
    (dv : d ∣ x) (big : 1 < d) : k < d := by
  by_contra! small
  have hd := Nat.dvd_gcd dv (Nat.dvd_factorial (by omega) small)
  change Nat.gcd x (Nat.factorial k) = 1 at unit
  rw [unit] at hd
  exact big.ne' (Nat.eq_one_of_dvd_one hd)

/-- After sieving through the cube root, distinct small prime
divisors cannot charge the same survivor. -/
theorem unique_factor {x k a b : ℕ} (top : x < (k+1)^3)
    (unit : x.Coprime (Nat.factorial k))
    (pa : a.Prime) (pb : b.Prime) (da : a ∣ x) (db : b ∣ x)
    (ha : a^2 ≤ x) (hb : b^2 ≤ x) : a = b := by
  by_contra ne
  have lt : a*b < x := by
    rw [Nat.pow_two] at ha hb
    rcases lt_or_gt_of_ne ne with h|h
    · exact (Nat.mul_lt_mul_of_pos_right h pb.pos).trans_le hb
    · exact (Nat.mul_lt_mul_of_pos_left h pa.pos).trans_le ha
  have dv := ((Nat.coprime_primes pa pb).mpr ne).mul_dvd_of_dvd_of_dvd da db
  obtain ⟨c,hc⟩ := dv
  have cl : 1 < c := by
    by_contra! bad
    have t := Nat.mul_le_mul_left (a*b) bad
    rw [Nat.mul_one, ← hc] at t
    exact lt.not_ge t
  have dc : c ∣ x := ⟨a*b,hc.trans (Nat.mul_comm _ _)⟩
  apply top.not_ge
  rw [show (k+1)^3 = ((k+1)*(k+1))*(k+1) by rw [Nat.pow_succ,Nat.pow_two], hc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (rough unit da pa.one_lt) (rough unit db pb.one_lt))
    (rough unit dc cl)

/-- Exact correction for composite candidates. The sum has no
multiplicity loss, including when the candidate is a prime square. -/
theorem census (n k : ℕ) (x : ℕ → ℕ) (S : Finset ℕ)
    (top : n < (k+1)^3)
    (ok : ∀ q ∈ S, 1 < x q ∧ x q ≤ n ∧ (x q).Coprime (Nat.factorial k)) :
    (∑ d ∈ (Ioc k n.sqrt).filter Nat.Prime,
      (S.filter fun q => d ∣ x q ∧ d^2 ≤ x q).card) < S.card ↔
    ∃ q ∈ S, (x q).Prime := by
  let D := (Ioc k n.sqrt).filter Nat.Prime
  let U := fun d : ℕ => S.filter fun q => d ∣ x q ∧ d^2 ≤ x q
  have disj : (D : Set ℕ).PairwiseDisjoint U := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro q qa qb
    obtain ⟨s,da,sa⟩ := mem_filter.mp qa
    obtain ⟨_,db,sb⟩ := mem_filter.mp qb
    obtain ⟨_,le,c⟩ := ok q s
    exact ne (unique_factor (le.trans_lt top) c (mem_filter.mp ha).2
      (mem_filter.mp hb).2 da db sa sb)
  have union : D.biUnion U = S.filter (fun q => ¬ (x q).Prime) := by
    ext q
    rw [mem_biUnion,mem_filter]
    constructor
    · rintro ⟨d,hd,hq⟩
      obtain ⟨hs,dv,sq⟩ := mem_filter.mp hq
      have pd := (mem_filter.mp hd).2
      refine ⟨hs,fun pr => ?_⟩
      have equality := (Nat.prime_dvd_prime_iff_eq pd pr).mp dv
      rw [← equality, Nat.pow_two] at sq
      exact (not_lt_of_ge sq) (by
        simpa using Nat.mul_lt_mul_of_pos_left pd.one_lt pd.pos)
    · rintro ⟨hs,bad⟩
      obtain ⟨gt,up,unit⟩ := ok q hs
      have pd := Nat.minFac_prime gt.ne'
      have sq := Nat.minFac_sq_le_self (by omega : 0 < x q) bad
      have dv := Nat.minFac_dvd (x q)
      refine ⟨(x q).minFac,mem_filter.mpr ⟨mem_Ioc.mpr ⟨rough unit dv pd.one_lt,?_⟩,pd⟩,
        mem_filter.mpr ⟨hs,dv,sq⟩⟩
      exact Nat.le_sqrt.mpr (by simpa only [Nat.pow_two] using sq.trans up)
  change (∑ d ∈ D, (U d).card) < S.card ↔ _
  rw [← card_biUnion disj, union]
  have split := card_filter_add_card_filter_not (s:=S) (fun q => (x q).Prime)
  have ex : (∃ q ∈ S, (x q).Prime) ↔ 0 < (S.filter fun q => (x q).Prime).card := by
    rw [card_pos]
    simp only [Finset.Nonempty,mem_filter]
  rw [ex]
  omega

/-- The test at the cube-root cutoff is necessary and sufficient. -/
theorem criterion (n k : ℕ) (large : 10000000 < n) (lo : k^3 ≤ n) (top : n < (k+1)^3) :
    let x := fun q => n - (q + (n%2)*q)
    let S := (range n).filter (fun q => q.Prime ∧ (6*q-1).Prime ∧ (6*q+1).Prime ∧
      q < x q ∧ (x q).Coprime (Nat.factorial k))
    ((∑ d ∈ (Ioc k n.sqrt).filter Nat.Prime,
      (S.filter fun q => d ∣ x q ∧ d^2 ≤ x q).card) < S.card) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6*q-1).Prime ∧ (6*q+1).Prime ∧
        n = p+q+(n%2)*q := by
  intro x S
  have ok : ∀ q ∈ S, 1 < x q ∧ x q ≤ n ∧ (x q).Coprime (Nat.factorial k) := by
    intro q hq
    obtain ⟨_,pq,_,_,gt,unit⟩ := mem_filter.mp hq
    exact ⟨pq.one_lt.trans gt, Nat.sub_le _ _,unit⟩
  rw [census n k x S top ok]
  constructor
  · rintro ⟨q,hq,p⟩
    obtain ⟨_,pq,l,r,gt,_⟩ := mem_filter.mp hq
    refine ⟨x q,q,p,pq,gt,l,r,?_⟩
    unfold x at gt ⊢
    omega
  · rintro ⟨p,q,pp,pq,gt,l,r,eq⟩
    have cut : 3*k ≤ n := by
      by_cases small : k ≤ 2
      · omega
      have h := Nat.mul_le_mul_right k (Nat.pow_le_pow_left (by omega : 3 ≤ k) 2)
      rw [← Nat.pow_succ] at h
      change 9*k ≤ k^3 at h
      omega
    have h := Nat.mul_le_mul_right q (by omega : n%2 ≤ 1)
    rw [Nat.one_mul] at h
    have high : k < p := by omega
    have unit := pp.coprime_iff_not_dvd.mpr (mt pp.dvd_factorial.mp high.not_ge)
    have val : x q = p := by unfold x; omega
    refine ⟨q, mem_filter.mpr ⟨mem_range.mpr (by omega),pq,l,r,?_,?_⟩,?_⟩ <;>
      rwa [val]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220091.main := by
  intro finite tail n range
  by_cases small : n ≤ 10000000
  · exact finite n small range
  have large : 10000000 < n := by omega
  obtain ⟨k,hk,lt,h⟩ := tail n large
  exact (criterion n k large hk lt).mp h

end OMA.R_oeis_a220091_R2
