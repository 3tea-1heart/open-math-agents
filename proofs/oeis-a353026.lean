import OMAStatements.S_oeis_a353026
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.Set
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A353026: the least-exponent prime-factor permutation conjecture

Source: https://oeis.org/A353026 (Scott R. Shannon, April 18, 2022).

This proves existence, injectivity, and full positive range for the original
minimum rule. The selector minimizes factorization exponent among prime
divisors, breaking ties by the smallest prime. Its exact valuation behavior
on 2*q, 2^k*q, and 2*q^k supplies the recurrence argument. A two-step
least-unused-multiple argument rules out unbounded selected primes if queue
2 stops; missing numbers 2*q^k then bound every late output. Even terms
2^k*q force all other prime queues to recur.

The general queue-exhaustion viewpoint is also used for a different selector
in the public A363956 development:
https://the-omega-institute.github.io/trureturing-mdbook/Library/Factorization/shannon2023a363956.html
The present proof handles the distinct least-exponent selector of A353026.
The entry's separate empirical prime-successor observation is not asserted.
-/

open scoped BigOperators
open OMA.S_oeis_a353026

namespace A353026Proof

lemma selected_prime {r p : ℕ} (hr : r.Prime) (h : Selected r p) : p = r := by
  rcases (Nat.dvd_prime hr).mp h.2.1 with h1 | heq
  · exact False.elim (h.1.ne_one h1)
  · exact heq

lemma pick {q r p k : ℕ} (hq : q.Prime) (hr : r.Prime) (ne : q ≠ r)
    (hk : 2 ≤ k ∨ (k = 1 ∧ r < q)) (h : Selected (q^k*r) p) : p = r := by
  rcases h.1.dvd_mul.mp h.2.1 with d|d
  · have e := (Nat.prime_dvd_prime_iff_eq h.1 hq).mp (h.1.dvd_of_dvd_pow d)
    subst p
    have v : (q^k*r).factorization q = k ∧ (q^k*r).factorization r = 1 := by
      constructor <;> simp [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) hr.ne_zero,
        Nat.factorization_pow,hq.factorization,hr.factorization,ne,ne.symm]
    have := h.2.2 r hr (dvd_mul_left r (q^k))
    omega
  · exact (Nat.prime_dvd_prime_iff_eq h.1 hr).mp d

lemma exists_selected (x : ℕ) (hx : 1 < x) : ∃ p, Selected x p := by
  classical
  have hex : ∃ e, ∃ p, p.Prime ∧ p ∣ x ∧ x.factorization p = e := by
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    exact ⟨x.factorization p, p, hp, hpx, rfl⟩
  let e := Nat.find hex
  have hexp : ∃ p, p.Prime ∧ p ∣ x ∧ x.factorization p = e := Nat.find_spec hex
  let p := Nat.find hexp
  have hp : p.Prime ∧ p ∣ x ∧ x.factorization p = e := Nat.find_spec hexp
  refine ⟨p, hp.1, hp.2.1, ?_⟩
  intro q hq hqx
  constructor
  · have he : e ≤ x.factorization q := Nat.find_min' hex ⟨q, hq, hqx, rfl⟩
    omega
  · intro heq
    exact Nat.find_min' hexp ⟨hq, hqx, by omega⟩

lemma one_or_two_multiple {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hd : q ∣ m) (hle : m ≤ 2*q) : m = q ∨ m = 2*q := by
  obtain ⟨t, rfl⟩ := hd
  have htpos : 0 < t := by nlinarith
  have htbound : t ≤ 2 := by nlinarith
  rcases (show t = 1 ∨ t = 2 from by omega) with h | h
  · left; simp [h]
  · right; simp [h, mul_comm]

section Coverage
variable (a p : ℕ → ℕ)
variable (h0 : a 0 = 2)
variable (hp : ∀ n, Selected (a n) (p n))
variable (hs : ∀ n, IsLeast {m : ℕ | 0 < m ∧ p n ∣ m ∧ ∀ i ≤ n, a i ≠ m} (a (n+1)))
include h0 hp hs

lemma positive (n : ℕ) : 0 < a n := by
  cases n with
  | zero => omega
  | succ n => exact (hs n).1.1

lemma prime_queue (n : ℕ) : (p n).Prime := (hp n).1

lemma gt_one (n : ℕ) : 1 < a n := by
  cases n with
  | zero => omega
  | succ n =>
    have hle := Nat.le_of_dvd (positive a p h0 hp hs (n+1)) (hs n).1.2.1
    have := (prime_queue a p h0 hp hs n).two_le
    omega

lemma injective : Function.Injective a := by
  have hnot : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (hs k).1.2.2 i (by omega)
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hnot i j h hij)
  · exact h
  · exact False.elim (hnot j i h hij.symm)

lemma eventually_large (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n := by
  exact Filter.eventually_atTop.1 ((injective a p h0 hp hs).nat_tendsto_atTop.eventually
    (Filter.eventually_gt_atTop B))

/-- A queue chosen arbitrarily late exhausts all its positive multiples. -/
lemma queue_full (q : ℕ) (hrec : ∀ N, ∃ n ≥ N, p n = q)
    (m : ℕ) (hm : 0 < m) (hqm : q ∣ m) : m ∈ Set.range a := by
  by_contra hmiss
  have hmiss' : ∀ i, a i ≠ m := by simpa [Set.mem_range] using hmiss
  obtain ⟨N, hN⟩ := eventually_large a p h0 hp hs m
  obtain ⟨n, hn, hpn⟩ := hrec N
  have hle := (hs n).2 (show 0 < m ∧ p n ∣ m ∧ ∀ i ≤ n, a i ≠ m from
    ⟨hm, hpn ▸ hqm, fun i _ => hmiss' i⟩)
  have hgt := hN (n+1) (by omega)
  omega


/-- If queue 2 stopped, prime and twice-prime candidates force bounded
selected primes. Missing twice-prime-powers then bound all late outputs. -/
lemma two_recurrent : ∀ N, ∃ n ≥ N, p n = 2 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := h
  let B := 2 + ∑ i ∈ Finset.range (N+1), a i
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hearly : ∀ i ≤ N, a i < B := by
    intro i hi
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (a j))
      (Finset.mem_range.mpr (by omega : i < N+1))
    dsimp [B]
    omega
  have hmiss : ∀ m, B < m → (∀ q, Selected m q → q = 2) → ∀ i, a i ≠ m := by
    intro m hm hselect i heq
    by_cases hi : i ≤ N
    · have := hearly i hi; omega
    · have hsi : Selected m (p i) := heq ▸ hp i
      exact hN i (by omega) (hselect (p i) hsi)
  have hbound : ∀ n ≥ N, p n ≤ B := by
    intro n hn
    by_contra hbig
    let q := p n
    have hq : q.Prime := prime_queue a p h0 hp hs n
    have hq2 : q ≠ 2 := by dsimp [q]; omega
    have hqB : B < q := by dsimp [q]; omega
    have hmissing : ∀ i, a i ≠ 2*q := hmiss (2*q) (by omega)
      (fun t ht => pick (k:=1) hq Nat.prime_two hq2 (by omega) (by simpa [mul_comm] using ht))
    have hle := (hs n).2 (show 0 < 2*q ∧ p n ∣ 2*q ∧ ∀ i ≤ n, a i ≠ 2*q from
      ⟨by omega, dvd_mul_left _ _, fun i _ => hmissing i⟩)
    rcases one_or_two_multiple hq.pos (positive a p h0 hp hs (n+1)) (hs n).1.2.1 hle with heq | heq
    · have hnext : p (n+1) = q := selected_prime hq (heq ▸ hp (n+1))
      have hle2 := (hs (n+1)).2 (show 0 < 2*q ∧ p (n+1) ∣ 2*q ∧
          ∀ i ≤ n+1, a i ≠ 2*q from
        ⟨by omega, hnext ▸ dvd_mul_left q 2, fun i _ => hmissing i⟩)
      have hd2 : q ∣ a (n+2) := by simpa only [hnext] using (hs (n+1)).1.2.1
      rcases one_or_two_multiple hq.pos (positive a p h0 hp hs (n+2)) hd2 hle2 with heq2 | heq2
      · exact (hs (n+1)).1.2.2 (n+1) (by omega) (heq.trans heq2.symm)
      · exact hmissing (n+2) heq2
    · exact hmissing (n+1) heq
  let k := B+2
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hpowbig : ∀ q, q.Prime → B < 2*q^k := by
    intro q hq
    have ht : k < 2^k := Nat.lt_two_pow_self
    have hpow : 2^k ≤ q^k := Nat.pow_le_pow_left hq.two_le k
    dsimp [k] at *
    omega
  obtain ⟨K, hK⟩ := eventually_large a p h0 hp hs (2*B^k)
  let n := max K N
  have hnN : N ≤ n := le_max_right _ _
  have hpn := prime_queue a p h0 hp hs n
  have hp2 : p n ≠ 2 := hN n hnN
  have hmissing := hmiss (2*(p n)^k) (hpowbig (p n) hpn)
    (fun t ht => pick (k:=k) hpn Nat.prime_two hp2 (Or.inl hk) (by rwa [mul_comm]))
  have hle := (hs n).2 (show 0 < 2*(p n)^k ∧ p n ∣ 2*(p n)^k ∧
      ∀ i ≤ n, a i ≠ 2*(p n)^k from
    ⟨by have := pow_pos hpn.pos k; omega,
      dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _, fun i _ => hmissing i⟩)
  have hboundpow := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hbound n hnN) k)
  have hgt := hK (n+1) (by dsimp [n]; omega)
  omega

/-- Every even family 2^k*q with k>=2 selects the odd prime q. -/
lemma prime_recurrent (q : ℕ) (hq : q.Prime) : ∀ N, ∃ n ≥ N, p n = q := by
  classical
  by_cases hq2 : q = 2
  · subst q
    exact two_recurrent a p h0 hp hs
  intro N
  let B := 2 + ∑ i ∈ Finset.range (N+1), a i
  let k := B+2
  let m := 2^k*q
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hm : B < m := by
    have ht : k < 2^k := Nat.lt_two_pow_self
    have hmul := Nat.le_mul_of_pos_right (2^k) hq.pos
    dsimp [m, k] at *
    omega
  have htwo : 2 ∣ m := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  obtain ⟨i, hi⟩ := queue_full a p h0 hp hs 2 (two_recurrent a p h0 hp hs) m (by omega) htwo
  have hiN : N < i := by
    by_contra hn
    have hsum := Finset.single_le_sum (fun j _ => Nat.zero_le (a j))
      (Finset.mem_range.mpr (by omega : i < N+1))
    dsimp [B] at hm
    omega
  exact ⟨i, by omega, pick (k:=k) Nat.prime_two hq (Ne.symm hq2) (Or.inl hk) (by simpa only [hi, m] using hp i)⟩

lemma covers : Set.range a = Set.Ioi 1 := by
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    exact gt_one a p h0 hp hs n
  · intro hm
    change 1 < m at hm
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact queue_full a p h0 hp hs q (prime_recurrent a p h0 hp hs q hq) m (by omega) hqm

end Coverage

noncomputable def choosePrime (x : ℕ) : ℕ :=
  if h : 1 < x then (exists_selected x h).choose else 2

lemma chosen {x : ℕ} (h : 1 < x) : Selected x (choosePrime x) := by
  rw [choosePrime,dif_pos h]
  exact (exists_selected x h).choose_spec

noncomputable def seq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => sInf {m : ℕ | 0 < m ∧ choosePrime (seq (n+1)) ∣ m ∧ ∀ i, i ≤ n+1 → seq i ≠ m}
termination_by n => n
decreasing_by all_goals omega

lemma step (n : ℕ) : IsLeast {m : ℕ | 0 < m ∧ choosePrime (seq (n+1)) ∣ m ∧
    ∀ i ≤ n+1, seq i ≠ m} (seq (n+2)) := by
  conv => rhs; rw [seq]
  refine ⟨Nat.sInf_mem ?_, fun _ h => Nat.sInf_le h⟩
  let B := (Finset.range (n+2)).sup seq
  have hp : 0 < choosePrime (seq (n+1)) := by
    by_cases h : 1 < seq (n+1)
    · exact (chosen h).1.pos
    · simp [choosePrime,h]
  refine ⟨choosePrime (seq (n+1))*(B+1),Nat.mul_pos hp (Nat.succ_pos _),dvd_mul_right _ _,?_⟩
  intro i hi
  have h : seq i ≤ B := Finset.le_sup (f:=seq) (Finset.mem_range.mpr (by omega))
  exact ne_of_lt ((Nat.lt_succ_of_le h).trans_le (Nat.le_mul_of_pos_left _ hp))

lemma spec : Greedy seq := by
  refine ⟨by rw [seq],by rw [seq],fun n => ⟨_,chosen ?_,step n⟩⟩
  induction n with
  | zero => rw [seq]; decide
  | succ n ih =>
    exact (chosen ih).1.one_lt.trans_le (Nat.le_of_dvd (step n).1.1 (step n).1.2.1)

end A353026Proof
open A353026Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a353026.main := by
  refine ⟨⟨seq,spec⟩,fun a ha => ?_⟩
  choose p hp hs using ha.2.2
  let b := a ∘ Nat.succ
  have ht (n : ℕ) : IsLeast {m : ℕ | 0 < m ∧ p n ∣ m ∧ ∀ i ≤ n,b i ≠ m} (b (n+1)) := by
    refine ⟨⟨(hs n).1.1,(hs n).1.2.1,fun i hi => (hs n).1.2.2 (i+1) (by omega)⟩,?_⟩
    rintro m ⟨hm,hd,fresh⟩
    refine (hs n).2 ⟨hm,hd,?_⟩
    rintro (_|i) hi
    · rw [ha.1]
      exact ne_of_lt ((hp n).1.one_lt.trans_le (Nat.le_of_dvd hm hd))
    · exact fresh i (by omega)
  have hgt (i : ℕ) : a 0 ≠ a (i+1) :=
    by rw [ha.1];exact ne_of_lt (gt_one b p ha.2.1 hp ht i)
  constructor
  · rintro (_|i) (_|j) e
    · rfl
    · exact (hgt j e).elim
    · exact (hgt i e.symm).elim
    · exact congrArg Nat.succ (injective b p ha.2.1 hp ht e)
  · rw [←Nat.range_of_succ a,ha.1,covers b p ha.2.1 hp ht]
    ext m
    simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_Ioi]
    omega
