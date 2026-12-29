import OMAReductions.R_oeis_a350072_R1_H2_R1_H2_R1

-- Reduction oeis-a350072.R1.H2.R1.H2.R1.H2.R1 of step oeis-a350072.R1.H2.R1.H2.R1.H2
-- Credit: @neurofoo

namespace OMA.R_oeis_a350072_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_spec next_le)
open OMA.R_oeis_a350072_R1_H2_R1 (top_once)

-- Source: https://oeis.org/A350072
-- The top_once lemma is from PR 262672. The ordered-root and telescoping
-- arguments adapt my unit-cofactor case in PR 391053, independently of its verdict.
/-!
Write H(p) = p²+p+1, let m be the least base and M > N the top two.
Use Q and q for their respective successors. Here the quotient is Qc with
c > m. There is no a priori reason for it to be coprime to q.

Removing M from the two products and telescoping below M shows
  c m² M² < Q q²,   hence   c m² M < 2 q².
In particular c < q. The full square of q must occur in the quadratic
product. Two roots modulo q or a double factor at M now imply M > 4q.
Putting this back into both bounds gives
  2 c m² < q,   16 c m² < Q.
Thus all prime factors of c come from shifts of bases strictly below N.
Separate one extra successor from a composite cofactor, which requires
at least two shifts (possibly equal) and c ≥ (m+1)².
-/

/-- A single extra successor, with its base strictly below N. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → ∀ (m M N v : ℕ), m ∈ S → M ∈ S → N ∈ S → N < M → 17 ≤ m → 7 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∃ u ∈ S, m < u ∧ nextPrime u = m^2+m+1) →
    (∃ a ∈ S, a < M ∧ nextPrime M ∣ a^2+a+1) →
    m^2+m+1 ≤ nextPrime M → (∀ p ∈ S, p ≠ M → p ≤ N) →
    4 * nextPrime N < M → nextPrime N ∣ M^2+M+1 →
    v ∈ S → v < N → nextPrime M * nextPrime v ≤ 4^S.card →
    2*(nextPrime v * m^2) < nextPrime N →
    16*(nextPrime v * m^2) < nextPrime M →
    (∏ p ∈ S, nextPrime p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * (nextPrime M*nextPrime v)

/-- Two or more extra successors, one of them explicitly removed. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → ∀ (m M N v w b : ℕ), m ∈ S → M ∈ S → N ∈ S → N < M → 17 ≤ m → 7 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →
    (∃ u ∈ S, m < u ∧ nextPrime u = m^2+m+1) →
    (∃ a ∈ S, a < M ∧ nextPrime M ∣ a^2+a+1) →
    m^2+m+1 ≤ nextPrime M → (∀ p ∈ S, p ≠ M → p ≤ N) →
    4 * nextPrime N < M → nextPrime N ∣ M^2+M+1 →
    v ∈ S → v < N → w ∈ S → w < N → nextPrime w ∣ b → m < b →
    (m+1)^2 ≤ nextPrime v * b → nextPrime M * (nextPrime v * b) ≤ 4^S.card →
    2*((nextPrime v * b) * m^2) < nextPrime N →
    16*((nextPrime v * b) * m^2) < nextPrime M →
    (∏ p ∈ S, nextPrime p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * (nextPrime M*(nextPrime v*b))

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

lemma cancel_tail {a b c : ℕ} (h : a*c < b*c) : a < b := by
  by_contra! bad
  exact (not_le_of_gt h) (Nat.mul_le_mul_right c bad)

lemma balance (T : Finset ℕ) (m M q Q c : ℕ)
    (pos : 0 < Q) (pm : 0 < m) (pc : 0 < c)
    (base : m ≤ q)
    (bounds : ∀ p ∈ T, m ≤ p ∧ p.Prime ∧ nextPrime p ≤ q)
    (eq : Q^2 * (∏ p ∈ T, nextPrime p ^ 2) =
        ((M^2+M+1) * (∏ p ∈ T, (p^2+p+1))) * (Q*c)) :
    c*m^2*M^2 < Q*q^2 := by
  let A := ∏ p ∈ T, nextPrime p
  let B := ∏ p ∈ T, p
  let C := ∏ p ∈ T, (p^2+p+1)
  have chain : m*A ≤ q*B := chain_bound T.card m T q le_rfl base bounds
  have small : B^2 ≤ C := by
    dsimp only [B,C]
    rw [square_product T (fun p => p)]
    exact compare_product T
  have positive : 0 < C := by
    dsimp only [C]
    exact Finset.prod_pos (fun p _ => Nat.succ_pos _)
  have e : Q * A^2 = (M^2+M+1)*C*c := by
    apply Nat.eq_of_mul_eq_mul_left pos
    dsimp only [A,C]
    rw [← mul_assoc, ← pow_two, square_product T nextPrime, eq]
    ring
  have mulpos : 0 < c*m^2*C := Nat.mul_pos (Nat.mul_pos pc (pow_pos pm _)) positive
  apply cancel_tail (c := C)
  calc
    c*m^2*M^2*C = M^2*(c*m^2*C) := by ring
    _ < (M^2+M+1)*(c*m^2*C) :=
      Nat.mul_lt_mul_of_pos_right (by omega : M^2 < M^2+M+1) mulpos
    _ = ((M^2+M+1)*C*c)*m^2 := by ring
    _ = Q*(m*A)^2 := by rw [← e]; ring
    _ ≤ Q*(q*B)^2 := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left chain 2)
    _ = Q*q^2*B^2 := by ring
    _ ≤ Q*q^2*C := Nat.mul_le_mul_left _ small

lemma before_gap {m M q Q c : ℕ} (lo : 17 ≤ m) (qm : q < M) (ber : Q ≤ 2*M)
    (e : c*m^2*M^2 < Q*q^2) :
    c*m^2*M < 2*q^2 ∧ c < q := by
  have h : c*m^2*M < 2*q^2 := by
    apply cancel_tail (c := M)
    calc
      c*m^2*M*M = c*m^2*M^2 := by ring
      _ < Q*q^2 := e
      _ ≤ (2*M)*q^2 := Nat.mul_le_mul_right _ ber
      _ = 2*q^2*M := by ring
  refine ⟨h, ?_⟩
  have two : 2 ≤ m^2 := by
    have := Nat.pow_le_pow_left lo 2
    omega
  apply cancel_tail (c := 2*q)
  calc
    c*(2*q) = c*2*q := by ring
    _ ≤ c*m^2*M := Nat.mul_le_mul (Nat.mul_le_mul_left c two) qm.le
    _ < 2*q^2 := h
    _ = q*(2*q) := by ring

lemma after_gap {m M q Q c : ℕ} (gap : 4*q < M)
    (e : c*m^2*M^2 < Q*q^2) (h : c*m^2*M < 2*q^2) :
    2*(c*m^2) < q ∧ 16*(c*m^2) < Q := by
  constructor
  · apply cancel_tail (c := 2*q)
    calc
      2*(c*m^2)*(2*q) = c*m^2*(4*q) := by ring
      _ ≤ c*m^2*M := Nat.mul_le_mul_left _ gap.le
      _ < 2*q^2 := h
      _ = q*(2*q) := by ring
  apply cancel_tail (c := q^2)
  calc
    16*(c*m^2)*q^2 = c*m^2*(4*q)^2 := by ring
    _ ≤ c*m^2*M^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gap.le 2)
    _ < Q*q^2 := e

lemma from_shift (S : Finset ℕ) {k : ℕ} (big : 1 < k)
    (d : k ∣ ∏ p ∈ S, nextPrime p ^ 2) :
    ∃ v ∈ S, nextPrime v ∣ k := by
  have cp := Nat.minFac_prime (show k ≠ 1 by omega)
  have dk := Nat.minFac_dvd k
  obtain ⟨v,hv,dv⟩ := (cp.prime.dvd_finsetProd_iff _).mp (dk.trans d)
  have e := (Nat.prime_dvd_prime_iff_eq cp (next_spec v).2).mp (cp.dvd_of_dvd_pow dv)
  refine ⟨v,hv,?_⟩
  rw [← e]
  exact dk

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1_H2_R1_H2_R1.H2 := by
  intro single compound S many m M c hm hM lo card facts first incoming lower extra upper eq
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
  have pm : 0 < m := by omega
  have pc : 0 < c := by omega
  have energy : c*m^2*M^2 < nextPrime M*q^2 := by
    have mn := (facts N hN).1
    apply balance (S.erase M) m M q (nextPrime M) c (next_spec M).2.pos pm pc (by omega)
    · intro p hp
      have fp := facts p (mem_erase.mp hp).2
      exact ⟨fp.1,fp.2.2.1,next_le (small p hp).1 pq⟩
    rw [Finset.mul_prod_erase _ (fun p : ℕ => nextPrime p^2) hM,
        Finset.mul_prod_erase _ (fun p : ℕ => p^2+p+1) hM]
    exact eq
  have ber : nextPrime M ≤ 2*M := by
    obtain ⟨z,hz,lt,hi⟩ := Nat.exists_prime_lt_and_le_two_mul M (facts M hM).2.2.1.ne_zero
    exact le_trans (next_le lt hz) hi
  obtain ⟨rough,cq⟩ := before_gap lo qm ber energy
  have clean : Nat.Coprime q c := by
    apply pq.coprime_iff_not_dvd.mpr
    intro d
    exact (not_le_of_gt cq) (Nat.le_of_dvd pc d)
  have once := top_once (S.erase M) pq rq small
  have both : q^2 ∣ (M^2+M+1) * ∏ p ∈ S.erase M, (p^2+p+1) := by
    rw [Finset.mul_prod_erase _ (fun p : ℕ => p^2+p+1) hM]
    apply ((cop.mul_right clean).pow_left 2).dvd_of_dvd_mul_right
    rw [← eq]
    exact dvd_prod_of_mem (fun p => nextPrime p ^ 2) hN
  have top : q ∣ M^2+M+1 := by
    by_contra hd
    have cleanM := pq.coprime_iff_not_dvd.mpr hd
    exact once ((cleanM.pow_left 2).dvd_of_dvd_mul_left both)
  have gap : 4*q < M := by
    by_cases hit : q ∣ ∏ p ∈ S.erase M, (p^2+p+1)
    · obtain ⟨v,hv,dv⟩ := (pq.prime.dvd_finsetProd_iff _).mp hit
      obtain ⟨lv,rv⟩ := small v hv
      exact (ordered_roots pq rv rm rq lv qm dv top).1
    have free := pq.coprime_iff_not_dvd.mpr hit
    obtain ⟨k,hk⟩ := (free.pow_left 2).dvd_of_dvd_mul_right both
    have big : 1 < k := by
      by_contra! le
      have enough := Nat.pow_le_pow_left qm.le 2
      have upper_k := Nat.mul_le_mul_left (q^2) le
      rw [mul_one] at upper_k
      omega
    have d : k ∣ M^2+M+1 := by
      rw [hk]
      exact dvd_mul_left _ _
    have du : k ∣ ∏ p ∈ S, nextPrime p ^ 2 := by
      rw [eq]
      exact dvd_mul_of_dvd_left (d.trans (dvd_prod_of_mem (fun p => p^2+p+1) hM)) _
    obtain ⟨v,hv,dv⟩ := from_shift S big du
    have l := Nat.le_of_dvd (by omega : 0 < k) dv
    have low_v := (facts v hv).1
    have next_v := (next_spec v).1
    exact repeated_root_gap rm rq hk (by omega)
  obtain ⟨below,wide⟩ := after_gap gap energy rough
  have dc : c ∣ ∏ p ∈ S, nextPrime p ^ 2 := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have earlier (v : ℕ) (dv : nextPrime v ∣ c) : v < N := by
    have smallv : nextPrime v < nextPrime N := lt_of_le_of_lt (Nat.le_of_dvd pc dv) cq
    by_contra! ge
    have le := next_le (lt_of_le_of_lt ge (next_spec v).1) (next_spec v).2
    exact (not_le_of_gt smallv) le
  obtain ⟨v,hv,dv⟩ := from_shift S (show 1 < c by omega) dc
  have vn := earlier v dv
  obtain ⟨b,hb⟩ := dv
  by_cases one : b = 1
  · rw [one, mul_one] at hb
    rw [hb] at upper below wide eq
    exact single S many m M N v hm hM hN NM lo card facts first inc lower second
      gap top hv vn upper below wide eq
  have db : b ∣ c := ⟨nextPrime v, by rw [hb, mul_comm]⟩
  have big : 1 < b := by
    have pos : b ≠ 0 := by
      intro zero
      rw [zero,mul_zero] at hb
      omega
    omega
  obtain ⟨w,hw,dw⟩ := from_shift S big (db.trans dc)
  have wn := earlier w (dw.trans db)
  have mb : m < b := by
    have l := Nat.le_of_dvd (by omega : 0 < b) dw
    exact lt_of_le_of_lt (facts w hw).1 (lt_of_lt_of_le (next_spec w).1 l)
  have sq : (m+1)^2 ≤ nextPrime v*b := by
    rw [pow_two]
    have mv := (facts v hv).1
    have vn' := (next_spec v).1
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [hb] at upper below wide eq
  exact compound S many m M N v w b hm hM hN NM lo card facts first inc lower second
    gap top hv vn hw wn dw mb sq upper below wide eq

end OMA.R_oeis_a350072_R1_H2_R1_H2_R1_H2_R1
