import OMAReductions.R_oeis_a081237_R2_H2_R2

-- Step oeis-a081237.R2.H2.R2.H1: hypothesis H1 of reduction oeis-a081237.R2.H2.R2
-- Credit: @ordinarybob

/-!
# Proof of `oeis-a081237.R2.H2.R2.H1`

For every integer `n` with `21 < n < 100000`, we find an odd prime `q < n` such that
`2 * n - q` is also prime; setting `k = n - q` gives `0 < k < n`, `n - k = q`, and
`n + k = 2 * n - q`, so `moebius (n - k) = -1` and `moebius (n + k) = -1`.

Primality of odd integers below `200000` is certified by a repeated-doubling bitwise
sieve over the 85 odd primes `≤ 443`, and coverage of all `22 ≤ n < 100000` is checked
by a single bitwise OR over 60 small odd primes `q ≤ 383`.
-/

namespace OMA.P_oeis_a081237_R2_H2_R2_H1

private def boundN : ℕ := 100000

private def maskN : ℕ := (1 <<< boundN) - 1

private def smallOddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443]

private def usedPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 241, 251,
   271, 283, 293, 307, 311, 313, 331, 359, 383]

private def repMaskClip (mask N step : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let m := repMaskClip mask N step k
    let sh := step * 2 ^ k
    if sh < N then (m ||| (m <<< sh)) &&& mask else m

private def compMask (mask N : ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps =>
    compMask mask N ps ||| ((repMaskClip mask N p 16 <<< ((3 * p - 1) / 2)) &&& mask)

private def primeMask : ℕ :=
  maskN ^^^ (compMask maskN boundN smallOddPrimes &&& maskN)

private def coverMask (mask pm : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs =>
    coverMask mask pm qs ||| ((pm <<< ((q + 1) / 2)) &&& (mask ^^^ ((1 <<< (q + 1)) - 1)))

private lemma testBit_one_shift_sub_one (N j : ℕ) :
    ((1 <<< N) - 1).testBit j = decide (j < N) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_repMaskClip (N step k t : ℕ)
    (ht : t < 2 ^ k) (hb : t * step < N) :
    (repMaskClip ((1 <<< N) - 1) N step k).testBit (t * step) = true := by
  induction k generalizing t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0
    simp [repMaskClip]
  | succ k ih =>
    simp only [repMaskClip]
    by_cases hsh : step * 2 ^ k < N
    · rw [if_pos hsh, Nat.testBit_and, Nat.testBit_or, testBit_one_shift_sub_one,
        decide_eq_true hb, Bool.and_true]
      by_cases hlt : t < 2 ^ k
      · rw [ih t hlt hb, Bool.true_or]
      · have hge : 2 ^ k ≤ t := Nat.le_of_not_lt hlt
        have ht' : t - 2 ^ k < 2 ^ k := by
          rw [Nat.pow_succ] at ht
          omega
        have hb' : (t - 2 ^ k) * step < N :=
          lt_of_le_of_lt (Nat.mul_le_mul_right step (Nat.sub_le t (2 ^ k))) hb
        have hle : step * 2 ^ k ≤ t * step := by
          rw [Nat.mul_comm step (2 ^ k)]
          exact Nat.mul_le_mul_right step hge
        have hsub : t * step - step * 2 ^ k = (t - 2 ^ k) * step := by
          rw [Nat.mul_comm step (2 ^ k), ← Nat.sub_mul]
        rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and, hsub,
          ih (t - 2 ^ k) ht' hb', Bool.or_true]
    · rw [if_neg hsh]
      have hlt : t < 2 ^ k := by
        by_contra hge
        have h1 : 2 ^ k ≤ t := Nat.le_of_not_lt hge
        have h2 : step * 2 ^ k ≤ t * step := by
          rw [Nat.mul_comm step (2 ^ k)]
          exact Nat.mul_le_mul_right step h1
        omega
      exact ih t hlt hb

private lemma testBit_compMask_zero (mask N : ℕ) (ps : List ℕ) :
    (compMask mask N ps).testBit 0 = true := by
  induction ps with
  | nil => simp [compMask]
  | cons p ps ih =>
    simp only [compMask, Nat.testBit_or, ih, Bool.true_or]

private lemma testBit_compMask_mem (N : ℕ) (ps : List ℕ) {p j : ℕ}
    (hp : p ∈ ps) (hj : j < N)
    {t : ℕ} (ht : t < 2 ^ 16) (heq : j = (3 * p - 1) / 2 + t * p) :
    (compMask ((1 <<< N) - 1) N ps).testBit j = true := by
  induction ps with
  | nil => cases hp
  | cons r rs ih =>
    simp only [compMask, Nat.testBit_or]
    rcases List.mem_cons.mp hp with rfl | hmem
    · have hle : (3 * p - 1) / 2 ≤ j := by omega
      have hsub : j - (3 * p - 1) / 2 = t * p := by omega
      have hb : t * p < N := by omega
      rw [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_one_shift_sub_one,
        decide_eq_true hj, Bool.and_true, decide_eq_true hle, Bool.true_and,
        hsub, testBit_repMaskClip N p 16 t ht hb, Bool.or_true]
    · rw [ih hmem, Bool.true_or]

private lemma mem_smallOddPrimes_aux :
    (List.range 448).all (fun p =>
      !(decide p.Prime && decide (p ≠ 2)) || smallOddPrimes.contains p) = true := by
  decide +kernel

private lemma mem_smallOddPrimes {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hle : p ≤ 447) :
    p ∈ smallOddPrimes := by
  have hmem : p ∈ List.range 448 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp mem_smallOddPrimes_aux p hmem
  have hcond : (decide p.Prime && decide (p ≠ 2)) = true := by
    simp [hp, h2]
  rw [hcond] at h
  simpa [List.contains_eq_mem] using h

private lemma prime_of_primeMask_testBit {j : ℕ} (h : primeMask.testBit j = true) :
    (2 * j + 1).Prime := by
  have h' : xor (maskN.testBit j) ((compMask maskN boundN smallOddPrimes &&& maskN).testBit j) = true := by
    simpa [primeMask, Nat.testBit_xor] using h
  have hj : j < boundN := by
    by_contra hge
    have hm : maskN.testBit j = false := by
      simp [maskN, testBit_one_shift_sub_one, hge]
    simp [hm, Nat.testBit_and] at h'
  have hm : maskN.testBit j = true := by
    simp [maskN, testBit_one_shift_sub_one, hj]
  have hcomp : (compMask maskN boundN smallOddPrimes).testBit j = false := by
    rw [Nat.testBit_and, hm, Bool.and_true] at h'
    cases hc : (compMask maskN boundN smallOddPrimes).testBit j <;> simp_all
  have hj0 : j ≠ 0 := by
    intro h0
    subst h0
    have hz := testBit_compMask_zero maskN boundN smallOddPrimes
    simp [hz] at hcomp
  set m := 2 * j + 1 with hm_def
  have hm2 : 2 ≤ m := by omega
  by_contra hnp
  set p := m.minFac with hp_def
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have hp_sq : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    omega
  have hp_le : p ≤ 447 := by
    have hm_lt : m < 200000 := by
      unfold boundN at hj
      omega
    by_contra hgt
    have h448 : 448 ≤ p := by omega
    have hsq448 : 448 * 448 ≤ p * p := Nat.mul_le_mul h448 h448
    rw [sq] at hp_sq
    omega
  have hp_mem : p ∈ smallOddPrimes := mem_smallOddPrimes hp_prime hp_ne2 hp_le
  obtain ⟨q, hq⟩ := hp_dvd
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp_ne2
    · exact hodd
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hq_ge : p ≤ q := by
    have hp_sq' : p * p ≤ p * q := by
      rw [← hq, ← sq]
      exact hp_sq
    exact Nat.le_of_mul_le_mul_left hp_sq' hp_prime.pos
  have hq_odd : q % 2 = 1 := by
    by_contra heven
    have h2q : q % 2 = 0 := by omega
    have : m % 2 = 0 := by
      rw [hq, Nat.mul_mod, h2q]
      simp
    omega
  have hq3 : 3 ≤ q := by omega
  set t := (q - 3) / 2
  have hq_eq : q = 2 * t + 3 := by omega
  have heq : j = (3 * p - 1) / 2 + t * p := by
    have hm_eq : 2 * j + 1 = 2 * (t * p) + 3 * p := by
      calc 2 * j + 1 = m := hm_def.symm
        _ = p * q := hq
        _ = p * (2 * t + 3) := by rw [hq_eq]
        _ = 2 * (t * p) + 3 * p := by ring
    omega
  have ht_lt : t < 2 ^ 16 := by
    have hm_lt : m < 200000 := by
      unfold boundN at hj
      omega
    have : 3 * (2 * t + 3) ≤ m := by
      rw [hq, hq_eq]
      exact Nat.mul_le_mul_right _ hp3
    omega
  have hct := testBit_compMask_mem boundN smallOddPrimes hp_mem hj ht_lt heq
  change (compMask maskN boundN smallOddPrimes).testBit j = true at hct
  simp [hct] at hcomp

private lemma usedPrimes_all_aux :
    usedPrimes.all (fun q => decide (q.Prime ∧ q % 2 = 1 ∧ 3 ≤ q ∧ q < boundN)) = true := by
  decide +kernel

private lemma usedPrimes_spec {q : ℕ} (hq : q ∈ usedPrimes) :
    q.Prime ∧ q % 2 = 1 ∧ 3 ≤ q ∧ q < boundN := by
  have h := List.all_eq_true.mp usedPrimes_all_aux q hq
  exact of_decide_eq_true h

private lemma exists_of_coverMask_testBit (qs : List ℕ) {n : ℕ}
    (hqs : ∀ q ∈ qs, q < boundN)
    (h : (coverMask maskN primeMask qs).testBit n = true) :
    ∃ q ∈ qs, q < n ∧ primeMask.testBit (n - (q + 1) / 2) = true := by
  induction qs with
  | nil => simp [coverMask] at h
  | cons q qs ih =>
    simp only [coverMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with htail | hhead
    · obtain ⟨r, hr, hlt, hpm⟩ := ih (fun x hx => hqs x (List.mem_cons_of_mem q hx)) htail
      exact ⟨r, List.mem_cons_of_mem q hr, hlt, hpm⟩
    · simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_xor,
        maskN, testBit_one_shift_sub_one, Bool.and_eq_true] at hhead
      obtain ⟨⟨_, hpm⟩, hxor⟩ := hhead
      have hqlt : q < boundN := hqs q (List.mem_cons_self ..)
      have hqn : q < n := by
        by_contra hle
        have h1 : n < q + 1 := by omega
        have h2 : n < boundN := by omega
        simp [h1, h2] at hxor
      exact ⟨q, List.mem_cons_self .., hqn, hpm⟩

private lemma cover_complete :
    ((coverMask maskN primeMask usedPrimes &&& (maskN ^^^ ((1 <<< 22) - 1))) ==
      (maskN ^^^ ((1 <<< 22) - 1))) = true := by
  decide +kernel

theorem main_proof : OMA.R_oeis_a081237_R2_H2_R2.H1 := by
  intro n hlo hhi _ _ _
  have hcov_eq :
      coverMask maskN primeMask usedPrimes &&& (maskN ^^^ ((1 <<< 22) - 1)) =
        maskN ^^^ ((1 <<< 22) - 1) :=
    eq_of_beq cover_complete
  have htarget : (maskN ^^^ ((1 <<< 22) - 1)).testBit n = true := by
    rw [Nat.testBit_xor, maskN, testBit_one_shift_sub_one, testBit_one_shift_sub_one]
    have h1 : n < boundN := hhi
    have h2 : ¬ (n < 22) := by omega
    simp [h1, h2]
  have hbit : (coverMask maskN primeMask usedPrimes).testBit n = true := by
    have h := congrArg (fun x => x.testBit n) hcov_eq
    rw [Nat.testBit_and, htarget, Bool.and_true] at h
    exact h
  obtain ⟨q, hq_mem, hq_lt, hpm⟩ :=
    exists_of_coverMask_testBit usedPrimes (fun x hx => (usedPrimes_spec hx).2.2.2) hbit
  obtain ⟨hq_prime, hq_odd, hq3, _⟩ := usedPrimes_spec hq_mem
  have h2n_prime : (2 * n - q).Prime := by
    have hp := prime_of_primeMask_testBit hpm
    have heq : 2 * (n - (q + 1) / 2) + 1 = 2 * n - q := by omega
    rwa [heq] at hp
  refine ⟨n - q, by omega, by omega, ?_, ?_⟩
  · have hsub : n - (n - q) = q := by omega
    rw [hsub]
    exact ArithmeticFunction.moebius_apply_prime hq_prime
  · have hadd : n + (n - q) = 2 * n - q := by omega
    rw [hadd]
    exact ArithmeticFunction.moebius_apply_prime h2n_prime

end OMA.P_oeis_a081237_R2_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a081237_R2_H2_R2.H1 :=
  OMA.P_oeis_a081237_R2_H2_R2_H1.main_proof
