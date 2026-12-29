import OMAStatements.S_oeis_a317058_c2
import Mathlib

/- OEIS A317058. Suppose the least composite witness is N = n+1.
The power sums force N to be squarefree with ∑_{p|N} 1/p > 1 over primes.
But minimality supplies additional information: n = 2m with m odd, and for
primes q < r dividing m, q-1 divides r-1 (otherwise qr is a smaller witness).
Hence the q-1 at least double. Bounding the reciprocal sum of divisors of m
and using (p-1)/2 ∣ m bounds the same prime reciprocal sum strictly below 1.
This uses minimality and does not settle the Agoh-Giuga conjecture. -/

namespace Direct317058

open Finset

theorem pow_sum (n k p : ℕ) (hp : p.Prime) (hk : 0 < k) (hd : p ∣ n) :
    (∑ i ∈ Finset.Icc 1 n, (i : ZMod p)^k) =
      if p-1 ∣ k then -((n/p : ℕ) : ZMod p) else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hcast : ∀ i ∈ Ico 1 p, (i : ZMod p) ≠ 0 := by
    intro i hi heq
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hval := ZMod.val_natCast_of_lt h2
    rw [heq, ZMod.val_zero] at hval
    omega
  have block : (∑ i ∈ range p, ((i : ZMod p) + 1)^k) =
      if p-1 ∣ k then (-1 : ZMod p) else 0 := by
    calc
      _ = ∑ i ∈ Ico 1 (p+1), (i : ZMod p)^k := by
        rw [sum_Ico_eq_sum_range]
        simp [add_comm]
      _ = ∑ i ∈ Ico 1 p, (i : ZMod p)^k := by
        rw [sum_Ico_succ_top hp.one_lt.le]
        simp [zero_pow hk.ne']
      _ = ∑ x : (ZMod p)ˣ, (x.val : ZMod p)^k := by
        refine sum_bij (fun i hi => Units.mk0 (i : ZMod p) (hcast i hi))
          (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro i hi j hj h
          have hh : (i : ZMod p) = (j : ZMod p) := congrArg Units.val h
          have hv := congrArg ZMod.val hh
          rwa [ZMod.val_natCast_of_lt (mem_Ico.mp hi).2,
            ZMod.val_natCast_of_lt (mem_Ico.mp hj).2] at hv
        · intro u _
          have hu : u.val.val ≠ 0 := by
            intro h
            apply u.ne_zero
            rw [← ZMod.natCast_zmod_val u.val, h, Nat.cast_zero]
          refine ⟨u.val.val, mem_Ico.mpr ⟨by omega, u.val.val_lt⟩, ?_⟩
          exact Units.ext (ZMod.natCast_zmod_val u.val)
      _ = _ := by simpa only [ZMod.card] using FiniteField.sum_pow_units (ZMod p) k
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left m hp.pos, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ZMod p)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, block]
    split_ifs <;> simp [neg_add_rev, add_comm]

theorem conditions (n : ℕ) (hn : 0 < n)
    (hs : (∑ i ∈ Finset.Icc 1 n, i ^ n) ≡ n [MOD (n+1)])
    (p : ℕ) (hp : p.Prime) (hd : p ∣ n+1) :
    (p-1 ∣ n) ∧ (((n+1)/p : ℕ) : ZMod p) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hs.of_dvd hd)
  have hz : (((n+1 : ℕ) : ZMod p)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hneg : (n : ZMod p) = -1 := by
    rw [Nat.cast_add, Nat.cast_one] at hz
    exact eq_neg_of_add_eq_zero_left hz
  rw [Nat.cast_sum, hneg] at hm
  simp only [Nat.cast_pow] at hm
  have hb := pow_sum (n+1) n p hp hn hd
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), hm, hz, zero_pow (by omega : n ≠ 0),
    add_zero] at hb
  split at hb
  · rename_i hpd
    exact ⟨hpd, neg_injective hb.symm⟩
  · exact False.elim (neg_ne_zero.mpr one_ne_zero hb)

/-- The congruences make N squarefree and the sum of the complementary
divisors congruent to 1 modulo N. Compositeness makes that sum exceed 1. -/
theorem lower (N : ℕ) (hN : 1 < N) (nc : ¬ N.Prime)
    (res : ∀ p : ℕ, p.Prime → p ∣ N → ((N/p : ℕ) : ZMod p) = 1) :
    1 < ∑ p ∈ N.primeFactors, (1 : ℚ)/p := by
  have hfree : Squarefree N := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    let _ : Fact p.Prime := ⟨hp⟩
    have dvd : p ∣ N := dvd_trans (dvd_mul_right p p) hd
    have hh := res p hp dvd
    rw [(ZMod.natCast_eq_zero_iff _ p).mpr ((Nat.dvd_div_iff_mul_dvd dvd).mpr hd)] at hh
    exact zero_ne_one hh
  let S := ∑ p ∈ N.primeFactors, N / p
  have hs : 1 < S := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by omega)
    have he := Nat.mul_div_cancel' hd
    have hq : 1 < N / p := by
      by_cases h : N / p = 0
      · rw [h, mul_zero] at he
        omega
      by_cases h' : N / p = 1
      · rw [h', mul_one] at he
        exact (nc (he ▸ hp)).elim
      exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr h) (Ne.symm h')
    exact lt_of_lt_of_le hq (Finset.single_le_sum (f := fun p => N / p)
      (fun _ _ => Nat.zero_le _) (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
  have hdiv : N ∣ S - 1 := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hfree]
    refine Finset.prod_primes_dvd _ (fun _ h => (Nat.prime_of_mem_primeFactors h).prime) ?_
    intro p hpm
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hd := Nat.dvd_of_mem_primeFactors hpm
    have eq : (S : ZMod p) = 1 := by
      unfold S
      rw [Nat.cast_sum, Finset.sum_eq_single_of_mem p hpm]
      · exact res p hp hd
      intro q hq hne
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      apply ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq)).mpr
        (Ne.symm hne)).dvd_of_dvd_mul_left
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)]
      exact hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), eq, Nat.cast_one, sub_self]
  have hlt : N < S := by
    have := Nat.le_of_dvd (by omega : 0 < S - 1) hdiv
    omega
  have hmul : (N : ℚ) * (∑ p ∈ N.primeFactors, (1 : ℚ)/p) = (S : ℚ) := by
    unfold S
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp)
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero), ← mul_div_assoc, mul_one]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℚ) ≤ N)
  rw [mul_one, hmul]
  exact_mod_cast hlt

theorem four (n : ℕ) (hd : 4 ∣ n) :
    (∑ i ∈ Finset.Icc 1 n, i^(4-1)) ≡ n [MOD 4] := by
  obtain ⟨t, rfl⟩ := hd
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, show 4 * t + 4 = 4 * t + 1 + 1 + 1 + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self, zero_mul]
    decide

theorem chain_lemma (m : ℕ) (hm : 0 < m) (_ho : Odd m)
    (hmin : ∀ k : ℕ, 1 < k → ¬ k.Prime →
      (∑ i ∈ Finset.Icc 1 (2*m), i^(k-1)) ≡ 2*m [MOD k] → 2*m+1 ≤ k) :
    ∀ q ∈ m.primeFactors, ∀ r ∈ m.primeFactors, q < r → q-1 ∣ r-1 := by
  intro q hq r hr hqr
  obtain ⟨hq', hqm, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨hr', hrm, _⟩ := Nat.mem_primeFactors.mp hr
  have hc := (Nat.coprime_primes hq' hr').mpr hqr.ne
  have hbound := Nat.le_of_dvd hm (hc.mul_dvd_of_dvd_of_dvd hqm hrm)
  have hk : 1 < q * r := one_lt_mul_of_lt_of_le hq'.one_lt hr'.one_lt.le
  have hq2 := hq'.two_le
  have hsplit (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a - 1 ∣ a*b-1) :
      a - 1 ∣ b - 1 := by
    have hab : b ≤ a*b := Nat.le_mul_of_pos_left _ ha
    rw [show a*b-1 = (a-1)*b + (b-1) by rw [Nat.sub_mul, one_mul]; omega] at h
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr h
  by_contra hn
  have hnq : ¬ q - 1 ∣ q*r-1 := fun h => hn (hsplit q r (by omega) (by omega) h)
  have hnr : ¬ r - 1 ∣ q*r-1 := by
    rw [Nat.mul_comm q r]
    intro h
    have := Nat.le_of_dvd (show 0 < q-1 by omega) (hsplit r q (by omega) (by omega) h)
    omega
  have hz (p : ℕ) (hp : p.Prime) (hd : p ∣ m) (hnp : ¬ p - 1 ∣ q*r-1) :
      (∑ i ∈ Finset.Icc 1 (2*m), i^(q*r-1)) ≡ 2*m [MOD p] := by
    have hd' : p ∣ 2*m := dvd_mul_of_dvd_right hd _
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sum, (ZMod.natCast_eq_zero_iff _ _).mpr hd']
    simp only [Nat.cast_pow]
    rw [pow_sum (2*m) (q*r-1) p hp (by omega) hd', if_neg hnp]
  have := hmin (q*r) hk (Nat.not_prime_mul hq'.ne_one hr'.ne_one)
    ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hz q hq' hqm hnq, hz r hr' hrm hnr⟩)
  omega

lemma recipDivisors (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, (1 : ℚ) / d) ≤
      ∏ q ∈ m.primeFactors, (q : ℚ) / (q - 1 : ℚ) := by
  have hprod : (m : ℚ) = ∏ q ∈ m.primeFactors, (q : ℚ) ^ m.factorization q := by
    have h := Nat.prod_factorization_pow_eq_self hm.ne'
    unfold Finsupp.prod at h
    rw [Nat.support_factorization] at h
    exact_mod_cast h.symm
  calc
    _ = (↑(∑ d ∈ m.divisors, d) : ℚ) / m := by
      rw [← Nat.sum_div_divisors m (fun d => d), Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hdm := (Nat.mem_divisors.mp hd).1
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
      rw [Nat.cast_div hdm (by positivity)]
      field_simp
    _ = (∏ q ∈ m.primeFactors, (∑ i ∈ range (m.factorization q + 1), (q : ℚ) ^ i)) /
          (∏ q ∈ m.primeFactors, (q : ℚ) ^ m.factorization q) := by
      rw [Nat.sum_divisors hm.ne', hprod]
      push_cast
      rfl
    _ ≤ _ := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
      intro q hq
      have hq2 : 2 ≤ (q : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
      rw [div_le_div_iff₀ (by positivity) (by linarith), geom_sum_mul, pow_succ]
      linarith

lemma chainProduct (s : Finset ℕ)
    (chain : ∀ q ∈ s, ∀ r ∈ s, q < r → q - 1 ∣ r - 1)
    (x : ℕ) (hx : 4 ≤ x) (bound : ∀ q ∈ s, x ≤ q - 1) :
    (∏ q ∈ s, (q : ℚ) / (q - 1 : ℚ)) < (x : ℚ) / (x - 2 : ℚ) := by
  induction s using Finset.induction_on_min generalizing x with
  | empty =>
    have hx' : 4 ≤ (x : ℚ) := by exact_mod_cast hx
    rw [prod_empty, lt_div_iff₀ (by linarith)]
    linarith
  | insert q s hmin ih =>
    have hq := bound q (mem_insert_self _ _)
    have hq' : (x : ℚ) + 1 ≤ q := by exact_mod_cast (show x + 1 ≤ q by omega)
    have hx' : 4 ≤ (x : ℚ) := by exact_mod_cast hx
    have hs := ih (fun a ha b hb => chain a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      (2 * x) (by omega) (by
        intro r hr
        have hqr := hmin r hr
        obtain ⟨v, hv⟩ := chain q (mem_insert_self _ _) r (mem_insert_of_mem hr) hqr
        have hv2 : 2 ≤ v := by
          by_contra! h
          interval_cases v <;> simp at hv <;> omega
        exact le_trans (Nat.mul_le_mul (show 2 ≤ v from hv2) hq) (by rw [mul_comm, ← hv]))
    push_cast at hs
    have hqs : q ∉ s := fun h => lt_irrefl _ (hmin q h)
    rw [prod_insert hqs]
    calc
      _ < (q : ℚ) / (q - 1 : ℚ) * ((2 * x : ℚ) / (2 * x - 2 : ℚ)) :=
        mul_lt_mul_of_pos_left hs (div_pos (by linarith) (by linarith))
      _ ≤ (((x : ℚ) + 1) / x) * ((2 * x : ℚ) / (2 * x - 2 : ℚ)) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (by linarith) (by linarith))
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      _ ≤ _ := by
        have h1 : 0 < (x : ℚ) - 2 := by linarith
        have h2 : 0 < 2 * (x : ℚ) - 2 := by linarith
        field_simp
        rw [div_le_iff₀ (by linarith)]
        nlinarith

lemma primeTailBound (m N : ℕ) (hm : 0 < m) (hne : N = 2 * m + 1)
    (fac : ∀ p ∈ N.primeFactors, p - 1 ∣ 2 * m) :
    2 * (∑ p ∈ N.primeFactors.erase 3, (1 : ℚ) / p) + 1 ≤
      ∏ q ∈ m.primeFactors, (q : ℚ) / (q - 1 : ℚ) := by
  let f : ℕ → ℕ := fun p => (p - 1) / 2
  have hf (p : ℕ) (hp : p ∈ N.primeFactors.erase 3) :
      p = 2 * f p + 1 ∧ 1 < f p ∧ f p ∣ m := by
    obtain ⟨h3, hpn⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have h2 := hprime.two_le
    have hodd := hprime.eq_two_or_odd.resolve_left (by
      intro he
      have hd := Nat.dvd_of_mem_primeFactors hpn
      rw [he] at hd
      omega)
    have heq : p = 2 * f p + 1 := by unfold f; omega
    refine ⟨heq, by omega, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ?_⟩
    rw [show 2 * f p = p - 1 by omega]
    exact fac p hpn
  have hsub : (N.primeFactors.erase 3).image f ⊆ m.divisors.erase 1 := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_erase.mpr ⟨(hf p hp).2.1.ne',
      Nat.mem_divisors.mpr ⟨(hf p hp).2.2, hm.ne'⟩⟩
  have hinj : Set.InjOn f (N.primeFactors.erase 3 : Set ℕ) := by
    intro p hp r hr h
    have hp' := (hf p hp).1
    have hr' := (hf r hr).1
    omega
  refine le_trans ?_ (recipDivisors m hm)
  rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr hm.ne'), Nat.cast_one, div_one,
    add_comm, Finset.mul_sum]
  apply add_le_add_right
  calc
    _ ≤ ∑ d ∈ (N.primeFactors.erase 3).image f, (1 : ℚ) / d := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum ?_
      intro p hp
      have he : (p : ℚ) = 2 * (f p : ℚ) + 1 := by exact_mod_cast (hf p hp).1
      have hd : 1 < (f p : ℚ) := by exact_mod_cast (hf p hp).2.1
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

theorem upper (m N : ℕ) (hm : 0 < m) (ho : Odd m) (hne : N = 2*m+1)
    (chain : ∀ q ∈ m.primeFactors, ∀ r ∈ m.primeFactors, q < r → q-1 ∣ r-1)
    (fac : ∀ p ∈ N.primeFactors, p-1 ∣ 2*m) :
    (∑ p ∈ N.primeFactors, (1 : ℚ) / p) < 1 := by
  have tail := primeTailBound m N hm hne fac
  have h5 (q : ℕ) (hq : q ∈ m.primeFactors.erase 3) : 4 ≤ q - 1 := by
    obtain ⟨hne3, hqm⟩ := Finset.mem_erase.mp hq
    have prime := Nat.prime_of_mem_primeFactors hqm
    have ge := prime.two_le
    have odd := prime.eq_two_or_odd.resolve_left (by
      intro he
      have hd := Nat.dvd_of_mem_primeFactors hqm
      rw [he] at hd
      obtain ⟨k, hk⟩ := ho
      omega)
    omega
  have hprod := chainProduct (m.primeFactors.erase 3)
    (fun q hq r hr => chain q (mem_of_mem_erase hq) r (mem_of_mem_erase hr))
    4 (by decide) h5
  norm_num at hprod
  by_cases h3 : 3 ∈ m.primeFactors
  · have hn3 : 3 ∉ N.primeFactors := by
      intro h
      have hm3 := Nat.dvd_of_mem_primeFactors h3
      have hd := Nat.dvd_of_mem_primeFactors h
      omega
    rw [Finset.erase_eq_of_notMem hn3, ← Finset.prod_erase_mul _ _ h3] at tail
    norm_num at tail ⊢
    linarith
  · rw [Finset.erase_eq_of_notMem h3] at hprod
    by_cases hn3 : 3 ∈ N.primeFactors
    · rw [← Finset.add_sum_erase _ _ hn3]
      norm_num at tail ⊢
      linarith
    · rw [Finset.erase_eq_of_notMem hn3] at tail
      norm_num at tail ⊢
      linarith

theorem finish : ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a317058_c2.a n ≠ n + 1 := by
  intro n hn ha
  let S := {k : ℕ | 1 < k ∧ ¬ k.Prime ∧
    (∑ i ∈ Finset.Icc 1 n, i^(k-1)) ≡ n [MOD k]}
  have he : sInf S = n + 1 := ha
  have hS : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at he
    omega
  have hmem : n + 1 ∈ S := he ▸ Nat.sInf_mem hS
  obtain ⟨hN, hcomp, hsum⟩ := hmem
  rw [Nat.add_sub_cancel] at hsum
  have hmin (k : ℕ) (hk : 1 < k) (hc : ¬ k.Prime)
      (hs : (∑ i ∈ Finset.Icc 1 n, i^(k-1)) ≡ n [MOD k]) : n+1 ≤ k := by
    rw [← he]
    exact Nat.sInf_le (s := S) ⟨hk, hc, hs⟩
  have hcond := conditions n hn hsum
  have hlo := lower (n+1) hN hcomp (fun p hp hd => (hcond p hp hd).2)
  have hfac (p : ℕ) (hp : p ∈ (n+1).primeFactors) : p-1 ∣ n :=
    (hcond p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).1
  have htwo : 2 ∣ n := by
    by_contra h
    have hsub : (n+1).primeFactors ⊆ ({2} : Finset ℕ) := by
      intro p hp
      apply Finset.mem_singleton.mpr
      apply (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_right
      intro ht
      exact h (dvd_trans (show 2 ∣ p-1 by omega) (hfac p hp))
    have hle : (∑ p ∈ (n+1).primeFactors, (1 : ℚ)/p) ≤
        ∑ p ∈ ({2} : Finset ℕ), (1 : ℚ)/p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    have := lt_of_lt_of_le hlo hle
    norm_num at this
  obtain ⟨m, rfl⟩ := htwo
  have hm : 0 < m := by omega
  have ho : Odd m := by
    apply Nat.not_even_iff_odd.mp
    intro h
    have hd : 4 ∣ 2*m := by obtain ⟨t, ht⟩ := h; omega
    have := hmin 4 (by decide) (by decide) (four _ hd)
    omega
  exact (not_lt_of_ge hlo.le) (upper m (2*m+1) hm ho rfl (chain_lemma m hm ho hmin) hfac)

end Direct317058

theorem OMA.solution : type_of% @OMA.S_oeis_a317058_c2.main := Direct317058.finish
