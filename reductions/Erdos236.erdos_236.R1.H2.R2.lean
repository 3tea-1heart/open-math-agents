import OMAReductions.R_Erdos236_erdos_236_R1

-- Reduction Erdos236.erdos_236.R1.H2.R2 of step Erdos236.erdos_236.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos236_erdos_236_R1_H2_R2

/-!
# A small-prime sieve and two moments on the exceptional integers

Put m = floor(log₂ n). For k < m a prime remainder exceeds both m and
sqrt n once m ≥ 4. The last exponent costs at most one representation.

First count the k < m for which n - 2^k is coprime to m!. Except on the
set S where more than m/(2K) exponents survive, this already suffices.
For j = floor(log₂(m)/2) we prove the unconditional bound

    j |S| ≤ 8 K 2^m    on    2^m ≤ n < 2^(m+1).

Indeed a = (2^j)! fits into the interval length. Each dyadic block of
divisors of a below 2^j contributes at least φ(a)/2 to the sum of
φ(a/d). Then count the permitted residues separately for each exponent.
This bounds the fraction of exceptions by a quantity tending to zero
for fixed K. The even case is also settled directly.

On the surviving odd integers, count distinct prime factors in (m, sqrt n]
for each remainder. Cap the count at twice h = floor(log m) to limit
the effect of a single highly composite remainder. A prime hit has count
zero. H1 asks for a lower estimate for single incidences and H2 an upper
estimate for ordered distinct pairs after capping. A second moment bound
then controls all the zero counts.

These two uniform estimates are open here. They are sufficient conditions,
with no assertion that they are necessary. The previous reduction uses
pairs of prime remainders at a fixed exponent gap. Here both factors in
a pair divide the same remainder, and neither estimate tests primality
of the remainder. For background on the moment approach see the working
report at https://www.erdosproblemaday.com/report/236.
-/

open Finset
open scoped Classical

/-- Count residues coprime to a using only the divisor a/d. -/
private lemma quotientBound {a d : ℕ} (ha : 0 < a) (hd : d ∣ a) :
    a.totient ≤ (d + 1) * (a / d).totient := by
  have hpos := Nat.div_pos (Nat.le_of_dvd ha hd) (Nat.pos_of_dvd_of_pos hd ha)
  have dv : a / d ∣ a := ⟨d, (Nat.div_mul_cancel hd).symm⟩
  have h := Nat.Ico_filter_coprime_le 0 a hpos.ne'
  rw [zero_add, Nat.div_div_self hd ha.ne', mul_comm] at h
  rw [Nat.totient_eq_card_coprime, range_eq_Ico]
  refine le_trans (card_le_card ?_) h
  intro x hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,hc.of_dvd_left dv⟩

/-- Each dyadic block of divisors pays for a copy of the totient. -/
private lemma blockPayment (a i : ℕ) (ha : 0 < a)
    (hd : ∀ d ∈ Ico 1 (2^(i+1)), d ∣ a) :
    a.totient ≤ 2 * ∑ d ∈ Ico (2^i) (2^(i+1)), (a / d).totient := by
  have hp : 0 < 2^i := by positivity
  have len : (Ico (2^i) (2^(i+1)) : Finset ℕ).card = 2^i := by
    rw [Nat.card_Ico,pow_succ]; omega
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ _d ∈ Ico (2^i) (2^(i+1)), a.totient := by simp [len]
    _ ≤ ∑ d ∈ Ico (2^i) (2^(i+1)), (2^i * 2) * (a / d).totient := by
      apply sum_le_sum
      intro d h
      obtain ⟨lo,hi⟩ := mem_Ico.mp h
      have dvd := hd d (mem_Ico.mpr ⟨hp.trans_le lo,hi⟩)
      rw [pow_succ] at hi
      exact (quotientBound ha dvd).trans (Nat.mul_le_mul_right _ hi)
    _ = _ := by rw [← mul_sum, mul_assoc]

private lemma wheelRatio (a j : ℕ) (ha : 0 < a)
    (hd : ∀ d ∈ Ico 1 (2^j), d ∣ a) :
    j * a.totient ≤ 2 * a := by
  have segments (k : ℕ) (hk : k ≤ j) :
      k * a.totient ≤ 2 * ∑ d ∈ Ico 1 (2^k), (a / d).totient := by
    induction k with
    | zero => simp
    | succ k ih =>
      have lo : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
      have hi : (2:ℕ)^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have dvd : ∀ d ∈ Ico 1 (2^(k+1)), d ∣ a := by
        intro d h
        obtain ⟨h1,h2⟩ := mem_Ico.mp h
        exact hd d (mem_Ico.mpr ⟨h1, h2.trans_le (Nat.pow_le_pow_right (by decide) hk)⟩)
      rw [Nat.succ_mul, ← sum_Ico_consecutive _ lo hi, Nat.mul_add]
      exact Nat.add_le_add (ih (by omega)) (blockPayment a k ha dvd)
  have sub : Ico 1 (2^j) ⊆ a.divisors := by
    intro d hd'
    exact Nat.mem_divisors.mpr ⟨hd d hd', ha.ne'⟩
  apply (segments j le_rfl).trans
  apply Nat.mul_le_mul_left
  exact (sum_le_sum_of_subset (f := fun d => (a/d).totient) sub).trans_eq
    ((Nat.sum_div_divisors a Nat.totient).trans (Nat.sum_totient a))

private lemma modulusSmall (m j : ℕ) (h : (2:ℕ)^(2*j) ≤ m) :
    (2^j : ℕ).factorial ≤ 2^m := by
  apply (Nat.factorial_le_pow _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [two_mul, pow_add] at h
  exact le_trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) h

/-- Sum the sieve over n first. A translation gives one ordinary interval per exponent. -/
private lemma shiftedSieve (m a k : ℕ) (ha : 0 < a) (hk : k < m)
    (hd : a ∣ m.factorial) :
    ((Ico (2^m) (2^(m+1))).filter fun n => m.factorial.Coprime (n - 2^k)).card ≤
      a.totient * (2^m / a + 1) := by
  have h : 2^k ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) hk.le
  refine le_trans (card_le_card_of_injOn (fun n => n - 2^k) ?_ ?_)
    (Nat.Ico_filter_coprime_le (2^m - 2^k) (2^m) ha.ne')
  · intro n hn
    obtain ⟨hn,hc⟩ := mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hn
    rw [pow_succ] at hhi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega,by dsimp; omega⟩,hc.of_dvd_left hd⟩
  · intro n hn n' hn' he
    have hn1 := (mem_Ico.mp (mem_filter.mp hn).1).1
    have hn2 := (mem_Ico.mp (mem_filter.mp hn').1).1
    dsimp at he
    omega

private lemma maskSum (m a : ℕ) (ha : 0 < a) (hd : a ∣ m.factorial) :
    (∑ n ∈ Ico (2^m) (2^(m+1)),
      ((range m).filter fun k => m.factorial.Coprime (n - 2^k)).card) ≤
      m * (a.totient * (2^m / a + 1)) := by
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  simpa only [card_range, smul_eq_mul] using
    (sum_le_card_nsmul (range m)
      (fun k => ((Ico (2^m) (2^(m+1))).filter fun n => m.factorial.Coprime (n - 2^k)).card)
      _ (fun k hk => shiftedSieve m a k ha (mem_range.mp hk) hd))

/-- At most 8K/j of a dyadic block can survive the small-factor sieve
with more than m/(2K) exponents. One can take j = floor(log₂(m)/2). -/
private lemma sparseMask (K m j : ℕ) (hm : 0 < m) (hj : (2:ℕ)^(2*j) ≤ m) :
    let S := (Ico (2^m) (2^(m+1))).filter fun n =>
      m < 2*K * ((range m).filter fun k => m.factorial.Coprime (n - 2^k)).card
    j * S.card ≤ 8 * K * 2^m := by
  let S := (Ico (2^m) (2^(m+1))).filter fun n =>
      m < 2*K * ((range m).filter fun k => m.factorial.Coprime (n - 2^k)).card
  let a := (2^j : ℕ).factorial
  have ha : 0 < a := Nat.factorial_pos _
  have hd : a ∣ m.factorial :=
    Nat.factorial_dvd_factorial ((Nat.pow_le_pow_right (by decide) (by omega : j ≤ 2*j)).trans hj)
  have hratio : j * a.totient ≤ 2 * a :=
    wheelRatio a j ha (fun _ h => Nat.dvd_factorial (mem_Ico.mp h).1 (mem_Ico.mp h).2.le)
  let f := fun n : ℕ => ((range m).filter fun k => m.factorial.Coprime (n - 2^k)).card
  have hs : S.card ≤ 2*K * (a.totient * (2^m / a + 1)) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = ∑ _n ∈ S, m := by simp [Nat.mul_comm]
      _ ≤ ∑ n ∈ S, 2*K * f n := sum_le_sum fun _ h => (mem_filter.mp h).2.le
      _ ≤ ∑ n ∈ Ico (2^m) (2^(m+1)), 2*K * f n :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ = 2*K * ∑ n ∈ Ico (2^m) (2^(m+1)), f n := (mul_sum ..).symm
      _ ≤ 2*K * (m * (a.totient * (2^m / a + 1))) :=
        Nat.mul_le_mul_left _ (maskSum m a ha hd)
      _ = _ := by ring
  have hq : a * (2^m / a + 1) ≤ 2 * 2^m := by
    rw [Nat.mul_add,Nat.mul_one]
    have h1 := Nat.mul_div_le (2^m) a
    have h2 : a ≤ 2^m := modulusSmall m j hj
    omega
  calc
    j * S.card ≤ j * (2*K * (a.totient * (2^m / a + 1))) := Nat.mul_le_mul_left _ hs
    _ = 2*K * (j * a.totient) * (2^m / a + 1) := by ring
    _ ≤ 2*K * (2 * a) * (2^m / a + 1) := by gcongr
    _ = 4*K * (a * (2^m / a + 1)) := by ring
    _ ≤ 4*K * (2 * 2^m) := Nat.mul_le_mul_left _ hq
    _ = 8 * K * 2^m := by ring

/-- The last exponent can contribute at most one hit. Before it the
prime remainder is larger than m and its square is larger than n. -/
private lemma earlyPrime {n m k p : ℕ} (hn : 2^m ≤ n) (hm : 4 ≤ m) (hk : k < m)
    (hp : p + 2^k = n) : m < p ∧ n < p^2 := by
  have hb : 2*m < 2^m := by
    clear hp hk hn
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have h : 2^k * 2 ≤ (2:ℕ)^m := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hk
  have hmp : m < p := by omega
  have hs : 2*p < p^2 := by nlinarith
  exact ⟨hmp, by omega⟩

private lemma hitMask (n m : ℕ) (hn : 2^m ≤ n) (hm : 4 ≤ m) :
    ((range m).filter fun k => ∃ p : ℕ, p.Prime ∧ p + 2^k = n) ⊆
      ((range m).filter fun k => m.factorial.Coprime (n - 2^k)) := by
  intro k hk
  obtain ⟨hk,p,hp,h⟩ := mem_filter.mp hk
  have hl := (earlyPrime hn hm (mem_range.mp hk) h).1
  have : n - 2^k = p := by omega
  exact mem_filter.mpr ⟨hk, by rw [this]; exact (hp.coprime_factorial_of_lt hl).symm⟩

private lemma endpoints (n m : ℕ) :
    ((range (m+1)).filter fun k => ∃ p : ℕ, p.Prime ∧ p + 2^k = n).card ≤
      ((range m).filter fun k => ∃ p : ℕ, p.Prime ∧ p + 2^k = n).card + 1 := by
  rw [range_add_one,filter_insert]
  split
  · exact card_insert_le _ _
  · omega

private lemma scaleBound (K m : ℕ) (h : (2:ℕ)^(16*K) ≤ m) :
    8*K ≤ ⌊Real.log (m:ℝ)⌋₊ := by
  apply Nat.le_floor
  have ht : (2:ℝ)^(16*K) ≤ (m:ℝ) := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at hlog
  push_cast at *
  have := Real.log_two_gt_d9
  nlinarith [show 0 ≤ (K:ℝ) by positivity]


/-- A pointwise second factorial moment inequality. At a zero of f
the full square of the reference value can be charged to that zero. -/
private lemma localCharge (h t : ℕ) :
    (2*h - 1) * t ≤ t * (t - 1) + h^2 := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases hh : h = 0
  · simp [hh]
  have u : (2*h-1)*t + t = 2*h*t := by
    rw [← Nat.succ_mul, show (2*h-1).succ = 2*h by omega]
  have v : t*(t-1) + t = t*t := by
    rw [← Nat.mul_succ, show (t-1).succ = t by omega]
  have sq : 2*h*t ≤ h^2 + t*t := by
    rcases le_total h t with hle | hle
    · nlinarith [Nat.sub_add_cancel hle, Nat.zero_le ((t - h)^2)]
    · nlinarith [Nat.sub_add_cancel hle, Nat.zero_le ((h - t)^2)]
  omega

private lemma chargeSum (m h : ℕ) (f : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hf : ∀ k < m, P k → f k = 0) :
    h^2 * ((range m).filter P).card + (2*h - 1) * (∑ k ∈ range m, f k) ≤
      (∑ k ∈ range m, f k * (f k - 1)) + m*h^2 := by
  have hc : m*h^2 = ∑ _ ∈ range m, h^2 := by simp
  rw [hc,card_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  by_cases hp : P k
  · simp [hp,hf k (mem_range.mp hk) hp]
  · rw [if_neg hp,mul_zero,zero_add]
    exact localCharge _ _

private lemma fromMoments (K m h c A B : ℕ) (hk : 1 ≤ K) (hh : 8*K ≤ h)
    (hlo : (8*K-1)*h*m ≤ 8*K*A)
    (hhi : 8*K*B ≤ (8*K+1)*h^2*m)
    (hvar : h^2*c + (2*h-1)*A ≤ B + m*h^2) :
    2*K*c ≤ m := by
  have s := Nat.mul_le_mul_left (8*K) hvar
  have t := Nat.mul_le_mul_left (2*h-1) hlo
  have eq1 : (8*K - 1 : ℕ) + 1 = 8*K := by omega
  have eq2 : (2*h - 1 : ℕ) + 1 = 2*h := by omega
  have aux : 8*K*(h^2*c) ≤ (3*h+8*K-1)*h*m := by
    have h1 := congrArg (fun x : ℕ => (2*h-1)*x*h*m) eq1
    have h2 := congrArg (fun x : ℕ => x*(8*K)*h*m) eq2
    have h3 := congrArg (fun x : ℕ => x*h*m) eq2
    have h4 : (3*h+8*K-1) + 1 = 3*h+8*K := by omega
    have h5 := congrArg (fun x : ℕ => x*h*m) h4
    linarith only [s,t,hhi,h1,h2,h3,h5]
  have hp : 0 < h := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*h^2)
  calc
    4*h^2*(2*K*c) = 8*K*(h^2*c) := by ring
    _ ≤ (3*h+8*K-1)*h*m := aux
    _ ≤ (4*h)*h*m := by gcongr;omega
    _ = _ := by ring

private lemma evenHitBound (n m : ℕ) (hn : 2^m ≤ n) (hm : 4 ≤ m) (ho : ¬Odd n) :
    ((range m).filter fun k => ∃ p : ℕ, p.Prime ∧ p + 2^k = n).card ≤ 1 := by
  have allzero : ∀ k ∈ range m, (∃ p : ℕ, p.Prime ∧ p + 2^k = n) → k = 0 := by
    intro k hk h
    obtain ⟨p,hp,he⟩ := h
    have hlarge := (earlyPrime hn hm (mem_range.mp hk) he).1
    have hp' := hp.eq_two_or_odd.resolve_left (by omega)
    by_contra hne
    rw [Nat.odd_iff] at ho
    have heven : 2 ∣ (2:ℕ)^k := dvd_pow_self 2 hne
    omega
  rw [card_le_one]
  intro k hk t ht
  exact (allzero k (mem_filter.mp hk).1 (mem_filter.mp hk).2).trans
    (allzero t (mem_filter.mp ht).1 (mem_filter.mp ht).2).symm

private lemma primeZero (n m k H : ℕ) (hn : 2^m ≤ n) (hm : 4 ≤ m) (hk : k < m)
    (hit : ∃ p : ℕ, p.Prime ∧ p + 2^k = n) :
    min (2*H) (((n - 2^k).primeFactors.filter fun p => m < p ∧ p^2 ≤ n).card) = 0 := by
  obtain ⟨p,hp,h⟩ := hit
  have hlt := (earlyPrime hn hm hk h).2
  have he : n - 2^k = p := by omega
  rw [he]
  have empty : (p.primeFactors.filter fun q => m < q ∧ q^2 ≤ n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨hmem,_,hbound⟩ := mem_filter.mp hq
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hmem
    have : q = p := (Nat.dvd_prime hp).mp hd |>.resolve_left hq.ne_one
    subst q
    exact Nat.not_le.mpr hlt hbound
  simp [empty]
/-- Lower bound on the first moment of the capped count of medium prime factors. -/
def H1 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ M : ℕ, ∀ m ≥ M,
    let j := Nat.log 2 m / 2
    let S := (Ico (2^m) (2^(m+1))).filter fun n =>
      m < 2*K * ((range m).filter fun k => m.factorial.Coprime (n - 2^k)).card
    j * S.card ≤ 8*K*2^m →
    ∀ n ∈ S, Odd n →
      let h := ⌊Real.log (m:ℝ)⌋₊
      let f := fun k : ℕ => min (2*h)
        (((n - 2^k).primeFactors.filter fun p => m < p ∧ p^2 ≤ n).card)
      (8*K-1)*h*m ≤ 8*K * ∑ k ∈ range m, f k

/-- Upper bound on its second factorial moment, counting pairs of distinct factors. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ M : ℕ, ∀ m ≥ M,
    let j := Nat.log 2 m / 2
    let S := (Ico (2^m) (2^(m+1))).filter fun n =>
      m < 2*K * ((range m).filter fun k => m.factorial.Coprime (n - 2^k)).card
    j * S.card ≤ 8*K*2^m →
    ∀ n ∈ S, Odd n →
      let h := ⌊Real.log (m:ℝ)⌋₊
      let f := fun k : ℕ => min (2*h)
        (((n - 2^k).primeFactors.filter fun p => m < p ∧ p^2 ≤ n).card)
      8*K * (∑ k ∈ range m, f k * (f k - 1)) ≤ (8*K+1)*h^2*m


theorem main : H1 → H2 → OMA.R_Erdos236_erdos_236_R1.H2 := by
  intro low high K hk
  obtain ⟨M₁,h₁⟩ := low K hk
  obtain ⟨M₂,h₂⟩ := high K hk
  let M := max (max M₁ M₂) (max (2^(16*K)) (2*K+4))
  refine ⟨2^M, ?_⟩
  intro n hn
  let m := Nat.log 2 n
  have hm : M ≤ m := Nat.le_log_of_pow_le (by decide) hn
  have hm1 : M₁ ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hm2 : M₂ ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hm3 : 2^(16*K) ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm4 : 2*K + 4 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hn' : 2^m ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt ((by positivity : 0 < (2:ℕ)^M).trans_le hn))
  let P := fun k : ℕ => ∃ p : ℕ, p.Prime ∧ p + 2^k = n
  have body : 2*K * ((range m).filter P).card ≤ m := by
    by_cases he : Odd n
    · let j := Nat.log 2 m / 2
      have hj : (2:ℕ)^(2*j) ≤ m := by
        have h : 2*j ≤ Nat.log 2 m := Nat.mul_div_le _ _
        exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self 2 (by omega))
      let S := (Ico (2^m) (2^(m+1))).filter fun x =>
        m < 2*K * ((range m).filter fun k => m.factorial.Coprime (x - 2^k)).card
      have size : j * S.card ≤ 8*K*2^m := sparseMask K m j (by omega) hj
      by_cases hs : n ∈ S
      · let h := ⌊Real.log (m:ℝ)⌋₊
        let f := fun k : ℕ => min (2*h)
          (((n - 2^k).primeFactors.filter fun p => m < p ∧ p^2 ≤ n).card)
        have hz : ∀ k < m, P k → f k = 0 :=
          fun k h' hp => primeZero n m k h hn' (by omega) h' hp
        exact fromMoments K m h _ _ _ hk (scaleBound K m hm3)
          (h₁ m hm1 size n hs he) (h₂ m hm2 size n hs he) (chargeSum m h f P hz)
      · have hi : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) n
        have cap : 2*K * ((range m).filter fun k => m.factorial.Coprime (n - 2^k)).card ≤ m :=
          le_of_not_gt (fun h => hs (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn',hi⟩,h⟩))
        exact le_trans (Nat.mul_le_mul_left _ (card_le_card (hitMask n m hn' (by omega)))) cap
    · exact (Nat.mul_le_mul_left (2*K) (evenHitBound n m hn' (by omega) he)).trans (by omega)
  change K * ((range (m+1)).filter P).card ≤ m
  have hEnd : K * ((range (m+1)).filter P).card ≤ K * (((range m).filter P).card + 1) :=
    Nat.mul_le_mul_left K (endpoints n m)
  rw [Nat.mul_add,mul_one] at hEnd
  rw [Nat.mul_assoc] at body
  omega

end OMA.R_Erdos236_erdos_236_R1_H2_R2
