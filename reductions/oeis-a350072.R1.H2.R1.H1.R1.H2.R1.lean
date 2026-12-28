import OMAReductions.R_oeis_a350072_R1_H2_R1_H1_R1

-- Reduction oeis-a350072.R1.H2.R1.H1.R1.H2.R1 of step oeis-a350072.R1.H2.R1.H1.R1.H2
-- Credit: @neurofoo

namespace OMA.R_oeis_a350072_R1_H2_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_spec next_le)
open OMA.R_oeis_a350072_R1_H2_R1 (top_once)

-- Source: https://oeis.org/A350072
-- This uses the top_once lemma from the merged reduction in PR 262672.
/-!
Let H(p) = p²+p+1, let M and N be the two largest bases with M > N
and let Q and q be their respective successors. All factors except H(M)
together can supply at most one q. But the quotient is exactly Q,
so the full product must supply two copies of q.

If H(M) supplies both, its residual factor must exceed the smallest
base m. Otherwise it shares q with some H(a), a < q. In this case
M-a or M+a+1 is a multiple of q, with multiplier respectively
0 or 5 modulo 6. Both cases force M > 4q. Telescoping the prime
shifts strictly below M then gives Q > (4m)².
-/

/-- A square at the top. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → ∀ (m M N : ℕ), m ∈ S → M ∈ S → N ∈ S → N < M → 17 ≤ m → 5 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∃ u ∈ S, m < u ∧ nextPrime u = m^2+m+1) →
    (∃ a ∈ S, a < M ∧ nextPrime M ∣ a^2+a+1) →
    m^2+m+1 ≤ nextPrime M → nextPrime M ≤ 4^S.card →
    (∀ v ∈ S, v ≠ M → v ≤ N) →
    4 * nextPrime N < M → (4*m)^2 < nextPrime M →
    (∃ k : ℕ, m < k ∧ M^2+M+1 = (nextPrime N)^2*k) →
    (∏ p ∈ S, nextPrime p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * nextPrime M

/-- Two distinct roots, one below q and one above 4q. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → ∀ (m M N : ℕ), m ∈ S → M ∈ S → N ∈ S → N < M → 17 ≤ m → 5 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∃ u ∈ S, m < u ∧ nextPrime u = m^2+m+1) →
    (∃ a ∈ S, a < M ∧ nextPrime M ∣ a^2+a+1) →
    m^2+m+1 ≤ nextPrime M → nextPrime M ≤ 4^S.card →
    (∀ v ∈ S, v ≠ M → v ≤ N) →
    4 * nextPrime N < M → (4*m)^2 < nextPrime M →
    nextPrime N ∣ M^2+M+1 →
    (∃ a ∈ S, a ≤ N ∧ nextPrime N ∣ a^2+a+1 ∧
      (6 * nextPrime N ∣ M-a ∨
        ∃ b : ℕ, M+a+1 = nextPrime N * (6*b+5))) →
    (∏ p ∈ S, nextPrime p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * nextPrime M

lemma ordered_roots {a M q : ℕ} (hq : q.Prime) (ra : a%6=5) (rm : M%6=5)
    (rq : q%6=1) (lt : a < q) (gt : q < M)
    (ha : q ∣ a^2+a+1) (hm : q ∣ M^2+M+1) :
    4*q < M ∧ (6*q ∣ M-a ∨ ∃ b : ℕ, M+a+1 = q*(6*b+5)) := by
  have id : (M-a)*(M+a+1)+(a^2+a+1)=M^2+M+1 := by
    have h : M-a+a=M := by omega
    generalize M-a=d at h ⊢
    rw [← h]
    ring
  have diff : q ∣ (M-a)*(M+a+1) := by
    apply (Nat.dvd_add_iff_left ha).mpr
    rw [id]
    exact hm
  rcases hq.dvd_mul.mp diff with h|h
  · obtain ⟨k,hk⟩ := h
    have modk : k%6=0 := by
      have r := congrArg (fun n : ℕ => n%6) hk
      change (M-a)%6 = (q*k)%6 at r
      rw [Nat.mul_mod, rq, one_mul, Nat.mod_mod] at r
      omega
    have pos : k ≠ 0 := by
      intro e
      rw [e, mul_zero] at hk
      omega
    have lo := Nat.mul_le_mul_left q (by omega : 6 ≤ k)
    refine ⟨by omega, Or.inl ?_⟩
    obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero modk
    exact ⟨b, by rw [hk,hb]; ring⟩
  obtain ⟨k,hk⟩ := h
  have modk : k%6=5 := by
    have r := congrArg (fun n : ℕ => n%6) hk
    change (M+a+1)%6 = (q*k)%6 at r
    rw [Nat.mul_mod, rq, one_mul, Nat.mod_mod] at r
    omega
  have lo := Nat.mul_le_mul_left q (by omega : 5 ≤ k)
  exact ⟨by omega, Or.inr ⟨k/6, by rw [show 6*(k/6)+5=k by omega]; exact hk⟩⟩

lemma repeated_root_gap {M q k : ℕ} (rm : M%6=5) (rq : q%6=1)
    (h : M^2+M+1 = q^2*k) (big : 17 ≤ k) : 4*q < M := by
  by_contra! le
  have lo := Nat.mul_le_mul_left (q^2) big
  have hi := Nat.pow_le_pow_left (show M+1 ≤ 4*q by omega) 2
  nlinarith only [lo, hi, h, Nat.zero_le M, Nat.zero_le (q^2)]

lemma chain_bound (k m : ℕ) (S : Finset ℕ) (u : ℕ)
    (size : S.card ≤ k) (base : m ≤ u)
    (bounds : ∀ p ∈ S, m ≤ p ∧ p.Prime ∧ nextPrime p ≤ u) :
    m * (∏ p ∈ S, nextPrime p) ≤ u * (∏ p ∈ S, p) := by
  induction k generalizing S u with
  | zero =>
    have e := Finset.card_eq_zero.mp (show S.card = 0 by omega)
    simpa [e] using base
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simpa [e] using base
    let n := S.max' ne
    have hn : n ∈ S := max'_mem _ _
    obtain ⟨mn, pn, high⟩ := bounds n hn
    have sz : (S.erase n).card ≤ k := by
      rw [card_erase_of_mem hn]
      omega
    have bnd : ∀ p ∈ S.erase n, m ≤ p ∧ p.Prime ∧ nextPrime p ≤ n := by
      intro p hp
      obtain ⟨diff,mem⟩ := mem_erase.mp hp
      have lt := lt_of_le_of_ne (show p ≤ n from le_max' _ _ mem) diff
      exact ⟨(bounds p mem).1, (bounds p mem).2.1, next_le lt pn⟩
    have h := ih (S.erase n) n sz mn bnd
    rw [← Finset.mul_prod_erase _ nextPrime hn,
        ← Finset.mul_prod_erase _ (fun p : ℕ => p) hn]
    rw [mul_left_comm m (nextPrime n)]
    exact Nat.mul_le_mul high h

lemma square_product (S : Finset ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p)^2 = ∏ p ∈ S, f p ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih => rw [prod_insert h, prod_insert h, mul_pow, ih]

lemma compare_product (S : Finset ℕ) :
    (∏ p ∈ S, p^2) ≤ ∏ p ∈ S, (p^2+p+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    rw [prod_insert h, prod_insert h]
    exact Nat.mul_le_mul (by omega) ih

lemma beyond (T : Finset ℕ) (m M q Q : ℕ)
    (pos : 0 < Q) (gap : 4*q < M)
    (base : m ≤ q)
    (bounds : ∀ p ∈ T, m ≤ p ∧ p.Prime ∧ nextPrime p ≤ q)
    (eq : Q^2 * (∏ p ∈ T, nextPrime p ^ 2) =
        ((M^2+M+1) * (∏ p ∈ T, (p^2+p+1))) * Q) : (4*m)^2 < Q := by
  have chain := chain_bound T.card m T q le_rfl base bounds
  have small : (∏ p ∈ T, p)^2 ≤ ∏ p ∈ T, (p^2+p+1) := by
    rw [square_product T (fun p => p)]
    exact compare_product T
  have positive : 0 < ∏ p ∈ T, (p^2+p+1) :=
    Finset.prod_pos (fun p _ => Nat.succ_pos _)
  have e : Q * (∏ p ∈ T, nextPrime p)^2 =
      (M^2+M+1) * (∏ p ∈ T, (p^2+p+1)) := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [← mul_assoc, ← pow_two, square_product T nextPrime, eq, mul_comm _ Q]
  have lt : (4*q)^2 < M^2+M+1 := by
    have := Nat.pow_le_pow_left (show 4*q ≤ M by omega) 2
    omega
  by_contra! low
  have bad : Q * (∏ p ∈ T, nextPrime p)^2 <
      (M^2+M+1) * (∏ p ∈ T, (p^2+p+1)) := calc
    _ ≤ (4*m)^2 * (∏ p ∈ T, nextPrime p)^2 := Nat.mul_le_mul_right _ low
    _ = (4 * (m * (∏ p ∈ T, nextPrime p)))^2 := by rw [← mul_pow, mul_assoc]
    _ ≤ (4 * (q * (∏ p ∈ T, p)))^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 chain) 2
    _ = (4*q)^2 * (∏ p ∈ T, p)^2 := by rw [← mul_assoc, mul_pow]
    _ ≤ (4*q)^2 * (∏ p ∈ T, (p^2+p+1)) := Nat.mul_le_mul_left _ small
    _ < _ := Nat.mul_lt_mul_of_pos_right lt positive
  exact (ne_of_lt bad) e

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1_H2_R1_H1_R1.H2 := by
  intro square pair S many m M hm hM lo card facts first incoming lower upper eq
  obtain ⟨a,ha,alt,ad⟩ := incoming
  have inc : ∃ v ∈ S, v < M ∧ nextPrime M ∣ v^2+v+1 := by
    exact ⟨a,ha,alt,ad⟩
  have ne : (S.erase M).Nonempty := ⟨a,mem_erase.mpr ⟨alt.ne,ha⟩⟩
  let N := (S.erase M).max' ne
  have hN' : N ∈ S.erase M := max'_mem _ _
  obtain ⟨diff,hN⟩ := mem_erase.mp hN'
  have NM := lt_of_le_of_ne (facts N hN).2.1 diff
  have second : ∀ v ∈ S, v ≠ M → v ≤ N := by
    intro v hv d
    exact le_max' _ _ (mem_erase.mpr ⟨d,hv⟩)
  let q := nextPrime N
  have nq : N < q := (next_spec N).1
  have pq : q.Prime := (next_spec N).2
  have rq : q%6=1 := (facts N hN).2.2.2.2
  have rm := (facts M hM).2.2.2.1
  have qm : q < M := by
    have le : q ≤ M := next_le NM (facts M hM).2.2.1
    omega
  have mq := (next_spec M).1
  have cop : Nat.Coprime q (nextPrime M) := by
    apply pq.coprime_iff_not_dvd.mpr
    intro d
    have := (Nat.prime_dvd_prime_iff_eq pq (next_spec M).2).mp d
    omega
  have low (p : ℕ) (hp : p ∈ S.erase M) : p ≤ N := by
    exact second p (mem_erase.mp hp).2 (mem_erase.mp hp).1
  have small (p : ℕ) (hp : p ∈ S.erase M) : p < q ∧ p%6=5 :=
    ⟨lt_of_le_of_lt (low p hp) nq,(facts p (mem_erase.mp hp).2).2.2.2.1⟩
  have once := top_once (S.erase M) pq rq small
  have both : q^2 ∣ (M^2+M+1) * ∏ p ∈ S.erase M, (p^2+p+1) := by
    rw [Finset.mul_prod_erase _ (fun p : ℕ => p^2+p+1) hM]
    apply (cop.pow_left 2).dvd_of_dvd_mul_right
    rw [← eq]
    exact dvd_prod_of_mem (fun p => nextPrime p ^ 2) hN
  have top : q ∣ M^2+M+1 := by
    by_contra hd
    have c := pq.coprime_iff_not_dvd.mpr hd
    exact once ((c.pow_left 2).dvd_of_dvd_mul_left both)
  have bound (gap : 4*q < M) : (4*m)^2 < nextPrime M := by
    have mn := (facts N hN).1
    apply beyond (S.erase M) m M q (nextPrime M) (next_spec M).2.pos gap (by omega)
    · intro p hp
      have fp := facts p (mem_erase.mp hp).2
      have lt := (small p hp).1
      exact ⟨fp.1,fp.2.2.1,next_le lt pq⟩
    rw [Finset.mul_prod_erase _ (fun p : ℕ => nextPrime p^2) hM,
        Finset.mul_prod_erase _ (fun p : ℕ => p^2+p+1) hM]
    exact eq
  by_cases hit : q ∣ ∏ p ∈ S.erase M, (p^2+p+1)
  · obtain ⟨v,hv,dv⟩ := (pq.prime.dvd_finsetProd_iff _).mp hit
    obtain ⟨lv,rv⟩ := small v hv
    obtain ⟨gap,shape⟩ := ordered_roots pq rv rm rq lv qm dv top
    exact pair S many m M N hm hM hN NM lo card facts first inc lower upper second
      gap (bound gap) top ⟨v,(mem_erase.mp hv).2,low v hv,dv,shape⟩ eq
  have free := pq.coprime_iff_not_dvd.mpr hit
  obtain ⟨k,hk⟩ := (free.pow_left 2).dvd_of_dvd_mul_right both
  have big : q^2 < M^2+M+1 := by
    have := Nat.pow_le_pow_left qm.le 2
    omega
  have nz : k ≠ 1 := by
    intro one
    rw [one,mul_one] at hk
    omega
  have pos : 0 < k := by
    by_contra! z
    rw [show k=0 by omega,mul_zero] at hk
    omega
  have cp := Nat.minFac_prime nz
  have dk := Nat.minFac_dvd k
  have d : k.minFac ∣ M^2+M+1 := by
    rw [hk]
    exact dvd_mul_of_dvd_right dk _
  have du : k.minFac ∣ ∏ p ∈ S, nextPrime p ^ 2 := by
    rw [eq]
    exact dvd_mul_of_dvd_left (d.trans (dvd_prod_of_mem (fun p => p^2+p+1) hM)) _
  obtain ⟨v,hv,dv⟩ := (cp.prime.dvd_finsetProd_iff _).mp du
  have e := (Nat.prime_dvd_prime_iff_eq cp (next_spec v).2).mp (cp.dvd_of_dvd_pow dv)
  have mk : m < k := by
    have := Nat.le_of_dvd pos dk
    have := (facts v hv).1
    have := (next_spec v).1
    omega
  have gap := repeated_root_gap rm rq hk (by omega)
  exact square S many m M N hm hM hN NM lo card facts first inc lower upper second
    gap (bound gap) ⟨k,mk,hk⟩ eq

end OMA.R_oeis_a350072_R1_H2_R1_H1_R1_H2_R1
