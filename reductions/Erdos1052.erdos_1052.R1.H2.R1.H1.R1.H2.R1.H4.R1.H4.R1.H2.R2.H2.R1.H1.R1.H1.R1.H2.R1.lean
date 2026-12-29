import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Unitary perfect numbers with 23 as the only repeated odd prime

The merged parent by @rudyschnare-tech supplies the two divisibility ledgers,
the factor-chain step, and the Lucas certificate checker. We apply the
Aurifeuillean factorization to every divisor of half the exponent of 2,
and exclude eight possible valuations of the exponent of 23 using explicit
modular certificates. The three remaining cases have exact valuations 13
and 14, or valuation at least 22.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_R1 (ud_one_add_dvd ud_pow_add_one_dvd ledger3_kill ledger5_kill
  chain_step prime_of_cert)

lemma not_dvd_twenty_three (a : ℕ) : ¬ 23 ∣ 2 ^ a + 1 := by
  have hh : a = 11 * (a / 11) + a % 11 := (Nat.div_add_mod a 11).symm
  have hm : (2 ^ a + 1) % 23 = (2 ^ (a % 11) + 1) % 23 := by
    nth_rw 1 [hh]
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  intro hv
  rw [Nat.dvd_iff_mod_eq_zero, hm] at hv
  generalize hr : a % 11 = r at hv
  have hr' : r < 11 := hr ▸ Nat.mod_lt a (by decide)
  interval_cases r <;> norm_num at hv

lemma aurif (a d : ℕ) (ha : a % 4 = 2) (hd : d ∣ a / 2)
    (hbad : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ v : ℕ, v ∣ 2 ^ a + 1 ∧ v % 3 = 2 ∧ v % 2 = 1 ∧ ¬ 5 ∣ v ∧ ¬ 23 ∣ v := by
  obtain ⟨m, hm⟩ := hd
  have hmm : Odd m := by
    rw [Nat.odd_iff]
    have hmod := congrArg (fun z : ℕ => z % 2) hm
    change a / 2 % 2 = d * m % 2 at hmod
    rw [Nat.mul_mod, show d % 2 = 1 by omega] at hmod
    omega
  have hdiv : 2 ^ (2 * d) + 1 ∣ 2 ^ a + 1 := by
    have hh : a = 2 * d * m := by rw [mul_assoc, ← hm]; omega
    have hg := hmm.nat_add_dvd_pow_add_pow (2 ^ (2*d)) 1
    rw [one_pow, ← pow_mul, ← hh] at hg
    exact hg
  let x := 2 ^ d + 1
  let y := 2 ^ ((d+1)/2)
  have hxy : y ≤ x := by
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show (d + 1) / 2 ≤ d by omega)) (Nat.le_succ _)
  have hfac : (x+y) * (x-y) = 2 ^ (2*d) + 1 := by
    have hx : x - y + y = x := Nat.sub_add_cancel hxy
    have hy : y*y = 2 ^ d * 2 := by
      unfold y
      rw [← pow_add, show (d+1)/2 + (d+1)/2 = d+1 by omega, pow_succ]
    have hx2 : x * x = 2 ^ (2*d) + 1 + y*y := by
      rw [hy, two_mul, pow_add]
      unfold x
      ring
    nlinarith
  have heq : 2 ^ (2*d) + 1 = (x+y) * (x-y) := hfac.symm
  rw [heq] at hdiv
  have huse : ∀ v : ℕ, v ∣ 2 ^ a + 1 → (v % 30 = 11 ∨ v % 30 = 23) →
       ∃ w : ℕ, w ∣ 2 ^ a + 1 ∧ w % 3 = 2 ∧ w % 2 = 1 ∧ ¬ 5 ∣ w ∧ ¬ 23 ∣ w := by
    intro v hv he
    exact ⟨v, hv, by omega, by omega, by omega, fun h => not_dvd_twenty_three a (h.trans hv)⟩
  rcases hbad with hd5 | hd7
  · apply huse (x+y) ((dvd_mul_right _ _).trans hdiv)
    have hh : d = 8 * (d / 8) + 5 := by omega
    have hh' : (d+1)/2 = 4 * (d / 8) + 3 := by omega
    have hx : x % 15 = 3 := by
      unfold x
      nth_rw 1 [hh]
      rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hy : y % 15 = 8 := by
      unfold y
      rw [hh',pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hodd : (x+y)%2=1 := by
      unfold x y
      have h0 : 2 ^ d % 2 = 0 := by rw [Nat.pow_mod]; simp [show d ≠ 0 by omega]
      have h1 : 2 ^ ((d+1)/2) % 2 = 0 := by rw [Nat.pow_mod]; simp [show (d+1)/2 ≠ 0 by omega]
      omega
    omega
  · apply huse (x-y) ((dvd_mul_left _ _).trans hdiv)
    have hh : d = 8 * (d / 8) + 7 := by omega
    have hh' : (d+1)/2 = 4 * (d / 8) + 4 := by omega
    have hx : x % 15 = 9 := by
      unfold x
      nth_rw 1 [hh]
      rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hy : y % 15 = 1 := by
      unfold y
      rw [hh',pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hodd : (x+y)%2=1 := by
      unfold x y
      have h0 : 2 ^ d % 2 = 0 := by rw [Nat.pow_mod]; simp [show d ≠ 0 by omega]
      have h1 : 2 ^ ((d+1)/2) % 2 = 0 := by rw [Nat.pow_mod]; simp [show (d+1)/2 ≠ 0 by omega]
      omega
    omega

lemma all_divisors (a : ℕ) (ha : a % 4 = 2)
    (hkill : ∀ v : ℕ, v ∣ 2 ^ a + 1 → v % 3 = 2 → v % 2 = 1 → ¬ 5 ∣ v → ¬ 23 ∣ v → False) :
    ∀ d : ℕ, d ∣ a / 2 → d % 8 = 1 ∨ d % 8 = 3 := by
  intro d hd
  have hodd : d % 2 = 1 := by
    obtain ⟨m, hm⟩ := hd
    have hmod := congrArg (fun z : ℕ => z % 2) hm
    change a / 2 % 2 = d * m % 2 at hmod
    rw [Nat.mul_mod] at hmod
    by_contra hn
    rw [show d % 2 = 0 by omega] at hmod
    omega
  by_contra hbad
  obtain ⟨v, hv, h3, h2, h5, h23⟩ := aurif a d ha hd (by omega)
  exact hkill v hv h3 h2 h5 h23

set_option maxRecDepth 100000 in
theorem prime_725041153 : Nat.Prime 725041153 := by
  refine prime_of_cert 725041153 13 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,11,149]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num


lemma sqr_correct (p k : ℕ) :
    Nat.rec (motive := fun _ => ℕ) (23 % p) (fun _ r => (r * r) % p) k = 23 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (Nat.rec (motive := fun _ => ℕ) (23 % p) (fun _ r => (r * r) % p) k *
      Nat.rec (motive := fun _ => ℕ) (23 % p) (fun _ r => (r * r) % p) k) % p = _
    rw [ih, ← Nat.mul_mod, ← pow_two, ← pow_mul, ← pow_succ]

lemma dvd_cert (p k : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ) (23 % p) (fun _ r => (r * r) % p) k + 1) % p = 0) :
    p ∣ 23 ^ (2 ^ k) + 1 := by
  rw [sqr_correct, Nat.mod_add_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

set_option maxRecDepth 100000 in
theorem prime_22806529 : Nat.Prime 22806529 := by
  refine prime_of_cert 22806529 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 29]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 100000 in
theorem prime_159979143169 : Nat.Prime 159979143169 := by
  refine prime_of_cert 159979143169 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 163]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 100000 in
theorem prime_16239254568961 : Nat.Prime 16239254568961 := by
  refine prime_of_cert 16239254568961 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 173, 373]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num


lemma force_valuation (e n : ℕ) (he : e % 4096 = 0)
    (hp : ∀ K, e % (2 * K) = K → 23 ^ K + 1 ∣ 2 * n)
    (chain : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 23 → q ∣ 2 * n → q + 1 ∣ 2 * n)
    (kill : ∀ v : ℕ, v ∣ 2 * n → v % 3 = 2 → v % 2 = 1 → ¬ 5 ∣ v → ¬ 23 ∣ v → False)
    (kill5 : ∀ v : ℕ, v.Prime → v ∣ 2 * n → v % 5 = 4 → v ≠ 23 → False) :
    e % 16384 = 8192 ∨ e % 32768 = 16384 ∨ e % 4194304 = 0 := by
  have he13 : e % 8192 = 0 := by
    by_contra h
    have hd := (dvd_cert 725041153 12 (by decide +kernel)).trans (hp (2 ^ 12) (by omega))
    have hd1 := chain 725041153 prime_725041153 (by norm_num) (by norm_num) hd
    have hd2 : 211 ∣ 2 * n := (show 211 ∣ 725041153 + 1 by norm_num).trans hd1
    have hd3 := chain 211 (by norm_num) (by norm_num) (by norm_num) hd2
    have hd4 : 53 ∣ 2 * n := (show 53 ∣ 211 + 1 by norm_num).trans hd3
    exact kill 53 hd4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h13 : e % 16384 = 8192
  · exact Or.inl h13
  by_cases h14 : e % 32768 = 16384
  · exact Or.inr (Or.inl h14)
  right
  right
  have he15 : e % 32768 = 0 := by omega
  have he16 : e % 65536 = 0 := by
    by_contra hh
    have hd := (dvd_cert 65537 15 (by decide +kernel)).trans (hp (2 ^ 15) (by omega))
    exact kill 65537 hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he17 : e % 131072 = 0 := by
    by_contra hh
    have hd := (dvd_cert 77443760129 16 (by decide +kernel)).trans (hp (2 ^ 16) (by omega))
    exact kill 77443760129 hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he18 : e % 262144 = 0 := by
    by_contra hh
    have hd := (dvd_cert 22806529 17 (by decide +kernel)).trans (hp (2 ^ 17) (by omega))
    exact kill5 22806529 prime_22806529 hd (by norm_num) (by norm_num)
  have he19 : e % 524288 = 0 := by
    by_contra hh
    have hd := (dvd_cert 4340580353 18 (by decide +kernel)).trans (hp (2 ^ 18) (by omega))
    exact kill 4340580353 hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he20 : e % 1048576 = 0 := by
    by_contra hh
    have hd := (dvd_cert 957349889 19 (by decide +kernel)).trans (hp (2 ^ 19) (by omega))
    exact kill 957349889 hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he21 : e % 2097152 = 0 := by
    by_contra hh
    have hd := (dvd_cert 159979143169 20 (by decide +kernel)).trans (hp (2 ^ 20) (by omega))
    exact kill5 159979143169 prime_159979143169 hd (by norm_num) (by norm_num)
  have he22 : e % 4194304 = 0 := by
    by_contra hh
    have hd := (dvd_cert 16239254568961 21 (by decide +kernel)).trans (hp (2 ^ 21) (by omega))
    have hd1 := chain 16239254568961 prime_16239254568961 (by norm_num) (by norm_num) hd
    have hd2 : 15923 ∣ 2 * n := (show 15923 ∣ 16239254568961 + 1 by norm_num).trans hd1
    exact kill 15923 hd2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact he22


def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    n.factorization 23 % 16384 = 8192 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    (¬16927 ∣ n ∨ ¬262111 ∣ n) →
    padicValNat 2 n ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    n.factorization 23 % 32768 = 16384 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    (¬16927 ∣ n ∨ ¬262111 ∣ n) →
    padicValNat 2 n ≤ B

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    n.factorization 23 % 4194304 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    (¬16927 ∣ n ∨ ¬262111 ∣ n) →
    padicValNat 2 n ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hS he h20 h28 ha hcore hmiss
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n by omega)
  have h2m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have h23n : 23 ∣ n := (dvd_pow_self 23 (by decide : 2 ≠ 0)).trans (((hS 23).mpr rfl).2.2)
  have h23m := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 23), h23n, hn0⟩
  have hdiv : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [add_comm, ← Nat.factorization_def n Nat.prime_two]
    exact ud_one_add_dvd hn h2m
  have hkill := fun d hd => ledger3_kill (d := d) hn hS (by norm_num) (by norm_num) ha hd
  have hall := all_divisors (padicValNat 2 n) ha (fun v hv => hkill v (hv.trans hdiv))
  have hv := force_valuation (n.factorization 23) n he
    (fun _ hk => ud_pow_add_one_dvd hn h23m hk)
    (fun _ hq hq2 hq23 hd => chain_step hn hS hq hq2 hq23 hd)
    hkill (fun _ hq hd h5 h23 => ledger5_kill hn hS (by norm_num) ha hq hd h5 h23)
  rcases hv with ha' | hb' | hc'
  · exact le_trans (hA n hn hS ha' h20 h28 ha hall hcore hmiss) (le_max_left _ _)
  · exact le_trans (hB n hn hS hb' h20 h28 ha hall hcore hmiss)
      ((le_max_left B C).trans (le_max_right A _))
  · exact le_trans (hC n hn hS hc' h20 h28 ha hall hcore hmiss)
      ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1
