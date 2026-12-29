import OMAReductions.R_oeis_a365339_R3

/-!
# Short intervals for monotone totient chains
Credit: @cubeysoft

Write w = N - p + 1. Each composite in the chain has totient deficit
at most w. If w³ < p², it has exactly two prime factors with multiplicity.
If also (N-p)² ≤ 4(p-1), the two factors coincide and the interval fits
only one square. The prime required by H1 then gives a double crossing
that a singleton cannot supply. H2 uses only products of prime pairs
and their shifted products. H3 retains the wider intervals.
-/

namespace OMA.R_oeis_a365339_R3_H4_R1
open Finset

/-- A prime strictly above the floor of each qualifying prime square. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 5000000000 < q*(q-1)+1 →
  ∃ r : ℕ, r.Prime ∧ q*(q-1)+1 < r ∧ r < q^2

/-- Intermediate widths. The scores are explicit functions of two primes. -/
def H2 : Prop := ∀ p N : ℕ, 5000000000 < p → p < N → N < 2*p →
  4*(p-1) < (N-p)^2 → (N-p+1)^3 < p^2 →
  ∀ (C : Finset ℕ) (t : ℕ → ℕ), C ⊆ Ioc p N → N ∈ C →
  (∀ n ∈ C, ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a*b ∧
    t n = if a = b then a*(a-1) else (a-1)*(b-1)) →
  (∀ n ∈ C, p ≤ t n + 1) → MonotoneOn t (C : Set ℕ) →
  (∀ x : ℕ, p < x → x < N → 1 + (if x.Prime then 1 else 0) ≤
    (C.filter (fun n => x < n ∧ t n + 1 < x)).card) →
  C.card + Nat.primeCounting p ≤ Nat.primeCounting N

/-- Large widths. We can require the minimum score to attain the floor. -/
def H3 : Prop := ∀ p N : ℕ, 5000000000 < p → p < N → N < 2*p →
  p^2 ≤ (N-p+1)^3 →
  ∀ C : Finset ℕ, C ⊆ Ioc p N → N ∈ C →
  (∀ n ∈ C, ¬ Nat.Prime n) →
  (∀ n ∈ C, p ≤ n.totient + 1) → (∃ n ∈ C, n.totient + 1 = p) →
  MonotoneOn Nat.totient (C : Set ℕ) →
  (∀ x : ℕ, p < x → x < N → 1 + (if x.Prime then 1 else 0) ≤
    (C.filter (fun n => x < n ∧ n.totient + 1 < x)).card) →
  C.card + Nat.primeCounting p ≤ Nat.primeCounting N

lemma pair_score {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    (a*b).totient = if a = b then a*(a-1) else (a-1)*(b-1) := by
  split
  · next h =>
      subst b
      rw [← pow_two, Nat.totient_prime_pow ha (by decide)]
      simp
  · next h =>
      rw [Nat.totient_mul ((Nat.coprime_primes ha hb).mpr h),
        Nat.totient_prime ha, Nat.totient_prime hb]

lemma equal_bases {p a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hp : 1 ≤ p) (hl : p < a*b) (hf : p ≤ (a-1)*(b-1)+1)
    (hs : (a*b-p)^2 ≤ 4*(p-1)) : a = b := by
  have he : (a-1)*(b-1) + a + b = a*b+1 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  have hsum : a+b ≤ a*b-p+2 := by omega
  have hsq := Nat.pow_le_pow_left hsum 2
  have hm : (a+b)^2 ≤ 4*(a*b) := by
    nlinarith only [hsq, hs, Nat.sub_add_cancel hl.le, Nat.sub_add_cancel hp]
  have aux (x y : ℕ) (h : x < y) (hxy : (x+y)^2 ≤ 4*(x*y)) : False := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hd : 0 < d := by omega
    nlinarith only [hxy, Nat.mul_pos hd hd]
  rcases lt_trichotomy a b with h|h|h
  · exact (aux a b h hm).elim
  · exact h
  · exact (aux b a h (by rw [add_comm b a, mul_comm b a]; exact hm)).elim

lemma one_square {p N a b : ℕ} (h : (N-p)^2 ≤ 4*(p-1))
    (ha : p < a^2) (hb : p < b^2) (haN : a^2 ≤ N) (hbN : b^2 ≤ N) :
    a^2 = b^2 := by
  have aux (x y : ℕ) (hx : p < x^2) (hy : y^2 ≤ N) (hlt : x < y) : False := by
    have he : (x+1)^2 ≤ y^2 := Nat.pow_le_pow_left hlt 2
    have hxN : 2*x + p ≤ N := by nlinarith only [hx,he,hy]
    have hle : 2*x ≤ N-p := by omega
    have hh := Nat.pow_le_pow_left hle 2
    nlinarith only [hh, h, hx, Nat.sub_le p 1]
  rcases lt_trichotomy a b with hab|hab|hab
  · exact (aux a b ha hbN hab).elim
  · rw [hab]
  · exact (aux b a hb haN hab).elim

lemma prime_factor_deficit {a : ℕ} (ha : a.Prime) (m : ℕ) :
    (a*m).totient + m ≤ a*m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm]
    by_cases h : a ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd ha h]
      obtain ⟨k, rfl⟩ := h
      have hk : k < a*k := by
        have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e => hm (by simp [e]))
        simpa using Nat.mul_lt_mul_of_pos_right ha.one_lt hk0
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (ih k hk)
    · rw [Nat.totient_mul_of_prime_of_not_dvd ha h]
      have e : (a - 1) * m + m = a*m := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha.pos]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.totient_le m)) m).trans e.le

lemma two_factors {n w : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hd : n ≤ n.totient + w)
    (hw : w^3 < n^2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a*b := by
  have ha := Nat.minFac_prime (ne_of_gt hn)
  obtain ⟨m, he⟩ := Nat.minFac_dvd n
  have hm : 1 < m := by
    have hlt := (Nat.not_prime_iff_minFac_lt hn).mp hc
    by_contra! h
    exact (not_le_of_gt hlt) (he.le.trans (by simpa using Nat.mul_le_mul_left n.minFac h))
  have hmle : m ≤ w := by
    have h := prime_factor_deficit ha m
    rw [← he] at h
    omega
  refine ⟨n.minFac, m, ha, ?_, he⟩
  by_contra h
  have hdiv : m ∣ n := ⟨n.minFac, he.trans (Nat.mul_comm _ _)⟩
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (ne_of_gt hm)).two_le
    ((Nat.minFac_dvd m).trans hdiv)
  have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) h)
  apply (not_le_of_gt hw)
  calc
    n^2 = n.minFac^2 * m^2 := (congrArg (· ^ 2) he).trans (mul_pow _ _ _)
    _ ≤ m * m^2 := Nat.mul_le_mul_right _ hsq
    _ = m^3 := by ring
    _ ≤ w^3 := Nat.pow_le_pow_left hmle _

theorem main : H1 → H2 → H3 → OMA.R_oeis_a365339_R3.H4 := by
  intro gap pairs wide p N hp hlt hN C sub last comp floor mono cross
  by_cases cube : (N-p+1)^3 < p^2
  · have factors (n : ℕ) (hn : n ∈ C) :
        ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a*b := by
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (sub hn)
      have hf := floor n hn
      exact two_factors (by omega) (comp n hn) (w := N-p+1) (by omega)
        (cube.trans_le (Nat.pow_le_pow_left hlo.le 2))
    by_cases small : (N-p)^2 ≤ 4*(p-1)
    · have squares (n : ℕ) (hn : n ∈ C) : ∃ q : ℕ, q.Prime ∧ n = q^2 := by
        obtain ⟨a,b,ha,hb,rfl⟩ := factors n hn
        obtain ⟨hl,hu⟩ := mem_Ioc.mp (sub hn)
        have hf := floor _ hn
        rw [pair_score ha hb] at hf
        by_cases e : a = b
        · exact ⟨a, ha, by rw [← e, pow_two]⟩
        rw [if_neg e] at hf
        have hw := (Nat.pow_le_pow_left (Nat.sub_le_sub_right hu p) 2).trans small
        exact (e (equal_bases ha.one_lt hb.one_lt (by omega) hl hf hw)).elim
      obtain ⟨q,hq,hqN⟩ := squares N last
      have hsingle : C = {N} := by
        ext n
        rw [mem_singleton]
        refine ⟨fun hn => ?_, fun e => e.symm ▸ last⟩
        obtain ⟨b,_,eb⟩ := squares n hn
        obtain ⟨lo,hi⟩ := mem_Ioc.mp (sub hn)
        rw [eb, hqN]
        exact one_square small (eb ▸ lo) (hqN ▸ hlt) (eb ▸ hi) hqN.ge
      have hfloor := floor N last
      rw [hqN, pow_two, pair_score hq hq, if_pos rfl] at hfloor
      obtain ⟨r,hr,hrl,hrh⟩ := gap q hq (hp.trans_le hfloor)
      have hcross := cross r (hfloor.trans_lt hrl) (hrh.trans_eq hqN.symm)
      rw [if_pos hr] at hcross
      have hb := hcross.trans (card_filter_le _ _)
      rw [hsingle, card_singleton] at hb
      omega
    · refine pairs p N hp hlt hN (lt_of_not_ge small) cube C Nat.totient sub last
        ?_ floor mono cross
      intro n hn
      obtain ⟨a,b,ha,hb,he⟩ := factors n hn
      exact ⟨a,b,ha,hb,he,by rw [he, pair_score ha hb]⟩
  · have step : p+1 < N := by
      by_contra! h
      have e : N-p+1 = 2 := by omega
      rw [e] at cube
      have hp' : 3 ≤ p := by omega
      exact cube (lt_of_lt_of_le (by decide : 2^3 < 3^2) (Nat.pow_le_pow_left hp' 2))
    have hc := cross (p+1) (by omega) step
    obtain ⟨n,hn⟩ := card_pos.mp (lt_of_lt_of_le (by omega) hc)
    obtain ⟨hm,_,he⟩ := mem_filter.mp hn
    have hf := floor n hm
    exact wide p N hp hlt hN (le_of_not_gt cube) C sub last comp floor
      ⟨n, hm, by omega⟩ mono cross

end OMA.R_oeis_a365339_R3_H4_R1
