import OMAReductions.R_oeis_a079390_R1_H2_R1_H2_R2

-- Step oeis-a079390.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a079390.R1.H2.R1.H2.R2
-- Credit: @ordinarybob

/-!
Elementary pure-natural-number proof of Bertrand-type existence of a prime
`s ≡ 1 (mod 3)` in `[3x / 5, x)` for all primes `x ≥ 2^64` with `x ≡ 2 (mod 3)`.

Set `t = x / 30` and consider the arithmetic-progression products
`A = ∏_{k < 10t} (3k + 1)`, `B = ∏_{k < t} (3k + 2)`,
`C = ∏_{k < 6t} (3k + 1)`, `D = ∏_{k < 5t} (3k + 2)`.
Comparing `A * B` against `C * D` gives:
1. A factorial/binomial lower bound
   `C * D * 3200000 ^ t ≤ A * B * (30t + 1) * (3t + 1) * (10t + 1) * 46656 ^ t`.
2. Exact period-30 Legendre step bounds showing that for every prime `p ≠ 3`,
   every prime power `q = p^j` contributes at most `1` to `v_p(A*B) - v_p(C*D)`,
   contributes `≤ 0` whenever `q ≡ 1 (mod 3)` and `q ∈ (3t/2, 18t]`, and
   contributes `≤ 0` whenever `q ≡ 2 (mod 3)` and `q > 30t / 11`.
3. Under the contradiction assumption that no prime `s ≡ 1 (mod 3)` lies in
   `[3x / 5, x)`, every prime `p > (30t) / 11` with positive net exponent lies
   in `(18t, 18t + 18]`. Together with the elementary primorial bound
   `∏_{p ≤ M} p ≤ 4 ^ M` (`4 ^ ((30t)/11) ≤ 64 ^ t`), this yields
   `3200000 ^ t ≤ 2985984 ^ t * (30t + 1) ^ (21 + Nat.sqrt (30t))`,
   contradicting `t ≥ 2 ^ 58`.
-/

namespace OMA.P_oeis_a079390_R1_H2_R1_H2_R2_H1

open Finset

private def P1 (n : ℕ) : ℕ := ∏ k ∈ range n, (3 * k + 1)
private def P2 (n : ℕ) : ℕ := ∏ k ∈ range n, (3 * k + 2)

private lemma P1_pos (n : ℕ) : 0 < P1 n :=
  Finset.prod_pos fun _ _ => by omega

private lemma P2_pos (n : ℕ) : 0 < P2 n :=
  Finset.prod_pos fun _ _ => by omega

private lemma P1_succ (n : ℕ) : P1 (n + 1) = P1 n * (3 * n + 1) := by
  simp [P1, Finset.prod_range_succ]

private lemma P1_le_P2 (n : ℕ) : P1 n ≤ P2 n :=
  Finset.prod_le_prod' fun k _ => by omega

private lemma three_pow_mul_fac_eq (n : ℕ) :
    3 ^ n * n.factorial = ∏ k ∈ range n, (3 * (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, pow_succ]
    ring

private lemma P1_le_three_pow_mul_fac (n : ℕ) : P1 n ≤ 3 ^ n * n.factorial := by
  rw [three_pow_mul_fac_eq]
  exact Finset.prod_le_prod' fun k _ => by omega

private lemma P2_le_three_pow_mul_fac (n : ℕ) : P2 n ≤ 3 ^ n * n.factorial := by
  rw [three_pow_mul_fac_eq]
  exact Finset.prod_le_prod' fun k _ => by omega

private lemma three_pow_mul_fac_le_P1 (n : ℕ) :
    3 ^ n * n.factorial ≤ P1 n * (3 * n + 1) := by
  induction n with
  | zero => simp [P1]
  | succ n ih =>
    rw [P1_succ, pow_succ, Nat.factorial_succ]
    calc 3 ^ n * 3 * ((n + 1) * n.factorial)
        = (3 ^ n * n.factorial) * (3 * n + 3) := by ring
      _ ≤ (P1 n * (3 * n + 1)) * (3 * (n + 1) + 1) :=
          Nat.mul_le_mul ih (by omega)
      _ = P1 n * (3 * n + 1) * (3 * (n + 1) + 1) := by ring

private lemma three_pow_mul_fac_le_P2 (n : ℕ) :
    3 ^ n * n.factorial ≤ P2 n * (3 * n + 1) :=
  (three_pow_mul_fac_le_P1 n).trans (Nat.mul_le_mul_right _ (P1_le_P2 n))

private lemma two_pow_le_choose_central (n : ℕ) :
    2 ^ (2 * n) ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  rw [← Nat.sum_range_choose (2 * n)]
  calc ∑ k ∈ range (2 * n + 1), Nat.choose (2 * n) k
      ≤ ∑ _k ∈ range (2 * n + 1), Nat.choose (2 * n) n :=
        Finset.sum_le_sum fun k _ => by
          simpa [Nat.mul_div_cancel_left n (by decide : 0 < 2)] using
            Nat.choose_le_middle k (2 * n)
    _ = (2 * n + 1) * Nat.choose (2 * n) n := by simp

private lemma choose_mul_five_pow_le (t : ℕ) :
    Nat.choose (6 * t) t * 5 ^ (5 * t) ≤ 6 ^ (6 * t) := by
  have h : (1 + 5 : ℕ) ^ (6 * t) =
      ∑ k ∈ range (6 * t + 1), 1 ^ k * 5 ^ (6 * t - k) * Nat.choose (6 * t) k :=
    add_pow 1 5 (6 * t)
  have hmem : t ∈ range (6 * t + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun k => 1 ^ k * 5 ^ (6 * t - k) * Nat.choose (6 * t) k)
    (fun _ _ => Nat.zero_le _) hmem
  have hsub : 6 * t - t = 5 * t := by omega
  rw [hsub, one_pow, one_mul, mul_comm] at hle
  simpa [show (1 + 5 : ℕ) = 6 from rfl, h] using hle

private lemma factorial_ratio_lower (t : ℕ) :
    P1 (6 * t) * P2 (5 * t) * 3200000 ^ t ≤
      P1 (10 * t) * P2 t * (30 * t + 1) * (3 * t + 1) * (10 * t + 1) * 46656 ^ t := by
  have hA := three_pow_mul_fac_le_P1 (10 * t)
  have hB := three_pow_mul_fac_le_P2 t
  have hC := P1_le_three_pow_mul_fac (6 * t)
  have hD := P2_le_three_pow_mul_fac (5 * t)
  have h10 : Nat.choose (10 * t) (5 * t) * (5 * t).factorial * (5 * t).factorial =
      (10 * t).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 5 * t ≤ 10 * t by omega)
    simpa [show 10 * t - 5 * t = 5 * t by omega] using this
  have h6 : Nat.choose (6 * t) t * t.factorial * (5 * t).factorial = (6 * t).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show t ≤ 6 * t by omega)
    simpa [show 6 * t - t = 5 * t by omega] using this
  have hcore :
      P1 (6 * t) * P2 (5 * t) * Nat.choose (10 * t) (5 * t) ≤
        P1 (10 * t) * P2 t * (30 * t + 1) * (3 * t + 1) * Nat.choose (6 * t) t := by
    have hpos : 0 < t.factorial * (5 * t).factorial * (5 * t).factorial := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc P1 (6 * t) * P2 (5 * t) * Nat.choose (10 * t) (5 * t) *
            (t.factorial * (5 * t).factorial * (5 * t).factorial)
        = (P1 (6 * t) * P2 (5 * t)) *
            ((Nat.choose (10 * t) (5 * t) * (5 * t).factorial * (5 * t).factorial) *
              t.factorial) := by ring
      _ = P1 (6 * t) * P2 (5 * t) * ((10 * t).factorial * t.factorial) := by rw [h10]
      _ ≤ (3 ^ (6 * t) * (6 * t).factorial) * (3 ^ (5 * t) * (5 * t).factorial) *
            ((10 * t).factorial * t.factorial) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hC hD)
      _ = (3 ^ (10 * t) * (10 * t).factorial) * (3 ^ t * t.factorial) *
            (6 * t).factorial * (5 * t).factorial := by
          have hp : 3 ^ (6 * t) * 3 ^ (5 * t) = 3 ^ (10 * t) * 3 ^ t := by
            rw [← pow_add, ← pow_add, show 6 * t + 5 * t = 10 * t + t by omega]
          calc 3 ^ (6 * t) * (6 * t).factorial * (3 ^ (5 * t) * (5 * t).factorial) *
                  ((10 * t).factorial * t.factorial)
              = (3 ^ (6 * t) * 3 ^ (5 * t)) * (10 * t).factorial * t.factorial *
                  (6 * t).factorial * (5 * t).factorial := by ring
            _ = (3 ^ (10 * t) * 3 ^ t) * (10 * t).factorial * t.factorial *
                  (6 * t).factorial * (5 * t).factorial := by rw [hp]
            _ = _ := by ring
      _ ≤ (P1 (10 * t) * (3 * (10 * t) + 1)) * (P2 t * (3 * t + 1)) *
            (6 * t).factorial * (5 * t).factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hB))
      _ = P1 (10 * t) * P2 t * (30 * t + 1) * (3 * t + 1) *
            (Nat.choose (6 * t) t * t.factorial * (5 * t).factorial) * (5 * t).factorial := by
          rw [h6]; ring
      _ = P1 (10 * t) * P2 t * (30 * t + 1) * (3 * t + 1) * Nat.choose (6 * t) t *
            (t.factorial * (5 * t).factorial * (5 * t).factorial) := by ring
  have hbin1 : 2 ^ (10 * t) ≤ (10 * t + 1) * Nat.choose (10 * t) (5 * t) := by
    simpa [show 2 * (5 * t) = 10 * t by omega] using two_pow_le_choose_central (5 * t)
  have hbin2 := choose_mul_five_pow_le t
  have h3200 : (3200000 : ℕ) ^ t = 2 ^ (10 * t) * 5 ^ (5 * t) := by
    rw [show (3200000 : ℕ) = 2 ^ 10 * 5 ^ 5 by norm_num, mul_pow, ← pow_mul, ← pow_mul]
  have h46656 : (46656 : ℕ) ^ t = 6 ^ (6 * t) := by
    rw [show (46656 : ℕ) = 6 ^ 6 by norm_num, ← pow_mul]
  rw [h3200, h46656]
  calc P1 (6 * t) * P2 (5 * t) * (2 ^ (10 * t) * 5 ^ (5 * t))
      = P1 (6 * t) * P2 (5 * t) * 2 ^ (10 * t) * 5 ^ (5 * t) := by ring
    _ ≤ P1 (6 * t) * P2 (5 * t) * ((10 * t + 1) * Nat.choose (10 * t) (5 * t)) * 5 ^ (5 * t) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbin1)
    _ = (P1 (6 * t) * P2 (5 * t) * Nat.choose (10 * t) (5 * t)) * ((10 * t + 1) * 5 ^ (5 * t)) := by
        ring
    _ ≤ (P1 (10 * t) * P2 t * (30 * t + 1) * (3 * t + 1) * Nat.choose (6 * t) t) *
          ((10 * t + 1) * 5 ^ (5 * t)) :=
        Nat.mul_le_mul_right _ hcore
    _ = P1 (10 * t) * P2 t * (30 * t + 1) * (3 * t + 1) * (10 * t + 1) *
          (Nat.choose (6 * t) t * 5 ^ (5 * t)) := by ring
    _ ≤ P1 (10 * t) * P2 t * (30 * t + 1) * (3 * t + 1) * (10 * t + 1) * 6 ^ (6 * t) :=
        Nat.mul_le_mul_left _ hbin2

private lemma prime_prod_le_four_pow (n : ℕ) :
    ∏ p ∈ (Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      set N := n + 3
      by_cases heven : N % 2 = 0
      · have hnp : ¬ N.Prime := by
          intro hp
          rcases hp.eq_two_or_odd with h2 | hodd <;> omega
        have hsub : (Icc 1 N).filter Nat.Prime = (Icc 1 (N - 1)).filter Nat.Prime := by
          ext p
          simp only [mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have : p = N := by omega
            exact hnp (this ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        exact (ih (N - 1) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · set m := N / 2
        have hN : N = 2 * m + 1 := by omega
        have hm : 1 ≤ m := by omega
        have hsplit : (Icc 1 N).filter Nat.Prime =
            (Icc 1 (m + 1)).filter Nat.Prime ∪ (Icc (m + 2) N).filter Nat.Prime := by
          ext p
          simp only [mem_union, mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint ((Icc 1 (m + 1)).filter Nat.Prime)
            ((Icc (m + 2) N).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [mem_filter, mem_Icc] at hp1 hp2
          omega
        rw [hsplit, Finset.prod_union hdisj]
        have hlo : ∏ p ∈ (Icc 1 (m + 1)).filter Nat.Prime, p ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have hhi_dvd : ∏ p ∈ (Icc (m + 2) N).filter Nat.Prime, p ∣ Nat.choose N m := by
          apply Finset.prod_primes_dvd
          · intro p hp
            exact (Finset.mem_filter.mp hp).2.prime
          · intro p hp
            simp only [mem_filter, mem_Icc] at hp
            have hfac : Nat.choose N m * m.factorial * (m + 1).factorial = N.factorial := by
              have := Nat.choose_mul_factorial_mul_factorial (show m ≤ N by omega)
              simpa [show N - m = m + 1 by omega] using this
            have hdvdN : p ∣ N.factorial := hp.2.dvd_factorial.mpr hp.1.2
            rw [← hfac] at hdvdN
            have hnd1 : ¬ p ∣ (m + 1).factorial := by
              rw [hp.2.dvd_factorial]
              omega
            have hnd2 : ¬ p ∣ m.factorial := by
              rw [hp.2.dvd_factorial]
              omega
            rcases hp.2.dvd_mul.mp hdvdN with h12 | h3
            · rcases hp.2.dvd_mul.mp h12 with h1 | h2
              · exact h1
              · exact absurd h2 hnd2
            · exact absurd h3 hnd1
        have hchoose_pos : 0 < Nat.choose N m := Nat.choose_pos (by omega)
        have hhi : ∏ p ∈ (Icc (m + 2) N).filter Nat.Prime, p ≤ 4 ^ m := by
          have hle1 := Nat.le_of_dvd hchoose_pos hhi_dvd
          have hsym : Nat.choose N (m + 1) = Nat.choose N m := by
            have := Nat.choose_symm (show m ≤ N by omega)
            simpa [show N - m = m + 1 by omega] using this
          have hsum2 : Nat.choose N m + Nat.choose N (m + 1) ≤
              ∑ k ∈ range (N + 1), Nat.choose N k := by
            have hpair : ({m, m + 1} : Finset ℕ) ⊆ range (N + 1) := by
              intro k hk
              simp only [mem_insert, mem_singleton] at hk
              simp only [mem_range]
              omega
            have hs := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose N k) hpair
            rwa [Finset.sum_pair (by omega : m ≠ m + 1)] at hs
          rw [Nat.sum_range_choose, hsym, hN] at hsum2
          have h2 : 2 * Nat.choose (2 * m + 1) m ≤ 2 * 4 ^ m := by
            calc 2 * Nat.choose (2 * m + 1) m
                = Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) m := by ring
              _ ≤ 2 ^ (2 * m + 1) := hsum2
              _ = 2 * 4 ^ m := by
                  rw [pow_succ, pow_mul]
                  norm_num
                  ring
          exact hle1.trans (by rw [hN]; omega)
        calc (∏ p ∈ (Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Icc (m + 2) N).filter Nat.Prime, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hlo hhi
          _ = 4 ^ N := by rw [← pow_add, hN]; congr 1; omega

private lemma factorization_eq_sum_dvd {m p L : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hL : m < p ^ (L + 1)) :
    m.factorization p = ∑ j ∈ Icc 1 L, if p ^ j ∣ m then 1 else 0 := by
  set e := m.factorization p
  have heL : e ≤ L := by
    by_contra hgt
    have hpow : p ^ (L + 1) ∣ m :=
      (hp.pow_dvd_iff_le_factorization hm.ne').mpr (by omega)
    exact absurd (Nat.le_of_dvd hm hpow) (by omega)
  rw [Finset.sum_boole, Nat.cast_id]
  have hfilt : (Icc 1 L).filter (fun j => p ^ j ∣ m) = Icc 1 e := by
    ext j
    simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hm.ne']
    omega
  rw [hfilt, Nat.card_Icc]
  omega

private def c1 (N q : ℕ) : ℕ := (N / q + 2) / 3
private def c2 (N q : ℕ) : ℕ := (N / q + 1) / 3

private lemma card_filter_P1_mod1 {n q : ℕ} (hq : q % 3 = 1) :
    ((range n).filter (fun k => q ∣ 3 * k + 1)).card = c1 (3 * n) q := by
  have hqpos : 0 < q := by omega
  rw [← Finset.card_range (c1 (3 * n) q)]
  apply Finset.card_bij (fun k _ => ((3 * k + 1) / q) / 3)
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    rcases hk.2 with ⟨j, hj⟩
    have hj1 : j % 3 = 1 := by
      have : (q * j) % 3 = 1 := by omega
      rw [Nat.mul_mod, hq] at this
      omega
    have hdiv : (3 * k + 1) / q = j := by rw [hj, Nat.mul_div_cancel_left j hqpos]
    have hjle : j ≤ 3 * n / q := (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm]; omega)
    rw [hdiv]
    simp only [mem_range, c1]
    omega
  · intro k1 hk1 k2 hk2 heq
    simp only [mem_filter, mem_range] at hk1 hk2
    rcases hk1.2 with ⟨j1, hj1⟩
    rcases hk2.2 with ⟨j2, hj2⟩
    have hm1 : j1 % 3 = 1 := by
      have : (q * j1) % 3 = 1 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    have hm2 : j2 % 3 = 1 := by
      have : (q * j2) % 3 = 1 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    rw [hj1, hj2, Nat.mul_div_cancel_left j1 hqpos, Nat.mul_div_cancel_left j2 hqpos] at heq
    have : j1 = j2 := by omega
    rw [this] at hj1
    omega
  · intro i hi
    simp only [mem_range, c1] at hi
    have hmul : q * (3 * i + 1) ≤ 3 * n := by
      have h1 : 3 * i + 1 ≤ 3 * n / q := by omega
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hqpos).mp h1
    have hmod : (q * (3 * i + 1)) % 3 = 1 := by
      rw [Nat.mul_mod, hq]
      omega
    refine ⟨(q * (3 * i + 1) - 1) / 3, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have heq : 3 * ((q * (3 * i + 1) - 1) / 3) + 1 = q * (3 * i + 1) := by omega
      refine ⟨by omega, ?_⟩
      rw [heq]
      exact dvd_mul_right q (3 * i + 1)
    · have heq : 3 * ((q * (3 * i + 1) - 1) / 3) + 1 = q * (3 * i + 1) := by omega
      rw [heq, Nat.mul_div_cancel_left _ hqpos]
      omega

private lemma card_filter_P1_mod2 {n q : ℕ} (hq : q % 3 = 2) :
    ((range n).filter (fun k => q ∣ 3 * k + 1)).card = c2 (3 * n) q := by
  have hqpos : 0 < q := by omega
  rw [← Finset.card_range (c2 (3 * n) q)]
  apply Finset.card_bij (fun k _ => ((3 * k + 1) / q) / 3)
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    rcases hk.2 with ⟨j, hj⟩
    have hj2 : j % 3 = 2 := by
      have : (q * j) % 3 = 1 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    have hdiv : (3 * k + 1) / q = j := by rw [hj, Nat.mul_div_cancel_left j hqpos]
    have hjle : j ≤ 3 * n / q := (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm]; omega)
    rw [hdiv]
    simp only [mem_range, c2]
    omega
  · intro k1 hk1 k2 hk2 heq
    simp only [mem_filter, mem_range] at hk1 hk2
    rcases hk1.2 with ⟨j1, hj1⟩
    rcases hk2.2 with ⟨j2, hj2⟩
    have hm1 : j1 % 3 = 2 := by
      have : (q * j1) % 3 = 1 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    have hm2 : j2 % 3 = 2 := by
      have : (q * j2) % 3 = 1 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    rw [hj1, hj2, Nat.mul_div_cancel_left j1 hqpos, Nat.mul_div_cancel_left j2 hqpos] at heq
    have : j1 = j2 := by omega
    rw [this] at hj1
    omega
  · intro i hi
    simp only [mem_range, c2] at hi
    have hmul : q * (3 * i + 2) ≤ 3 * n := by
      have h1 : 3 * i + 2 ≤ 3 * n / q := by omega
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hqpos).mp h1
    have hmod : (q * (3 * i + 2)) % 3 = 1 := by
      rw [Nat.mul_mod, hq]
      omega
    refine ⟨(q * (3 * i + 2) - 1) / 3, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have heq : 3 * ((q * (3 * i + 2) - 1) / 3) + 1 = q * (3 * i + 2) := by omega
      refine ⟨by omega, ?_⟩
      rw [heq]
      exact dvd_mul_right q (3 * i + 2)
    · have heq : 3 * ((q * (3 * i + 2) - 1) / 3) + 1 = q * (3 * i + 2) := by omega
      rw [heq, Nat.mul_div_cancel_left _ hqpos]
      omega

private lemma card_filter_P2_mod1 {n q : ℕ} (hq : q % 3 = 1) :
    ((range n).filter (fun k => q ∣ 3 * k + 2)).card = c2 (3 * n) q := by
  have hqpos : 0 < q := by omega
  rw [← Finset.card_range (c2 (3 * n) q)]
  apply Finset.card_bij (fun k _ => ((3 * k + 2) / q) / 3)
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    rcases hk.2 with ⟨j, hj⟩
    have hj2 : j % 3 = 2 := by
      have : (q * j) % 3 = 2 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    have hdiv : (3 * k + 2) / q = j := by rw [hj, Nat.mul_div_cancel_left j hqpos]
    have hjle : j ≤ 3 * n / q := (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm]; omega)
    rw [hdiv]
    simp only [mem_range, c2]
    omega
  · intro k1 hk1 k2 hk2 heq
    simp only [mem_filter, mem_range] at hk1 hk2
    rcases hk1.2 with ⟨j1, hj1⟩
    rcases hk2.2 with ⟨j2, hj2⟩
    have hm1 : j1 % 3 = 2 := by
      have : (q * j1) % 3 = 2 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    have hm2 : j2 % 3 = 2 := by
      have : (q * j2) % 3 = 2 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    rw [hj1, hj2, Nat.mul_div_cancel_left j1 hqpos, Nat.mul_div_cancel_left j2 hqpos] at heq
    have : j1 = j2 := by omega
    rw [this] at hj1
    omega
  · intro i hi
    simp only [mem_range, c2] at hi
    have hmul : q * (3 * i + 2) ≤ 3 * n := by
      have h1 : 3 * i + 2 ≤ 3 * n / q := by omega
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hqpos).mp h1
    have hmod : (q * (3 * i + 2)) % 3 = 2 := by
      rw [Nat.mul_mod, hq]
      omega
    refine ⟨(q * (3 * i + 2) - 2) / 3, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have heq : 3 * ((q * (3 * i + 2) - 2) / 3) + 2 = q * (3 * i + 2) := by omega
      refine ⟨by omega, ?_⟩
      rw [heq]
      exact dvd_mul_right q (3 * i + 2)
    · have heq : 3 * ((q * (3 * i + 2) - 2) / 3) + 2 = q * (3 * i + 2) := by omega
      rw [heq, Nat.mul_div_cancel_left _ hqpos]
      omega

private lemma card_filter_P2_mod2 {n q : ℕ} (hq : q % 3 = 2) :
    ((range n).filter (fun k => q ∣ 3 * k + 2)).card = c1 (3 * n) q := by
  have hqpos : 0 < q := by omega
  rw [← Finset.card_range (c1 (3 * n) q)]
  apply Finset.card_bij (fun k _ => ((3 * k + 2) / q) / 3)
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    rcases hk.2 with ⟨j, hj⟩
    have hj1 : j % 3 = 1 := by
      have : (q * j) % 3 = 2 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    have hdiv : (3 * k + 2) / q = j := by rw [hj, Nat.mul_div_cancel_left j hqpos]
    have hjle : j ≤ 3 * n / q := (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm]; omega)
    rw [hdiv]
    simp only [mem_range, c1]
    omega
  · intro k1 hk1 k2 hk2 heq
    simp only [mem_filter, mem_range] at hk1 hk2
    rcases hk1.2 with ⟨j1, hj1⟩
    rcases hk2.2 with ⟨j2, hj2⟩
    have hm1 : j1 % 3 = 1 := by
      have : (q * j1) % 3 = 2 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    have hm2 : j2 % 3 = 1 := by
      have : (q * j2) % 3 = 2 := by omega
      rw [Nat.mul_mod, hq] at this; omega
    rw [hj1, hj2, Nat.mul_div_cancel_left j1 hqpos, Nat.mul_div_cancel_left j2 hqpos] at heq
    have : j1 = j2 := by omega
    rw [this] at hj1
    omega
  · intro i hi
    simp only [mem_range, c1] at hi
    have hmul : q * (3 * i + 1) ≤ 3 * n := by
      have h1 : 3 * i + 1 ≤ 3 * n / q := by omega
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hqpos).mp h1
    have hmod : (q * (3 * i + 1)) % 3 = 2 := by
      rw [Nat.mul_mod, hq]
      omega
    refine ⟨(q * (3 * i + 1) - 2) / 3, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have heq : 3 * ((q * (3 * i + 1) - 2) / 3) + 2 = q * (3 * i + 1) := by omega
      refine ⟨by omega, ?_⟩
      rw [heq]
      exact dvd_mul_right q (3 * i + 1)
    · have heq : 3 * ((q * (3 * i + 1) - 2) / 3) + 2 = q * (3 * i + 1) := by omega
      rw [heq, Nat.mul_div_cancel_left _ hqpos]
      omega

private lemma factorization_P1 {n p L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hL : 3 * n < p ^ (L + 1)) :
    (P1 n).factorization p =
      ∑ j ∈ Icc 1 L, if p ^ j % 3 = 1 then c1 (3 * n) (p ^ j) else c2 (3 * n) (p ^ j) := by
  have hne : ∀ k ∈ range n, 3 * k + 1 ≠ 0 := fun _ _ => by omega
  rw [P1, Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have h1 : ∑ k ∈ range n, (3 * k + 1).factorization p =
      ∑ k ∈ range n, ∑ j ∈ Icc 1 L, if p ^ j ∣ 3 * k + 1 then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact factorization_eq_sum_dvd (by omega) hp (by omega)
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_boole, Nat.cast_id]
  have hnd3 : ¬ 3 ∣ p ^ j := fun h => hp3 ((hp.dvd_iff_eq (by decide)).mp (Nat.prime_three.dvd_of_dvd_pow h))
  have hmod : p ^ j % 3 = 1 ∨ p ^ j % 3 = 2 := by
    have : p ^ j % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
    omega
  rcases hmod with hm1 | hm2
  · rw [if_pos hm1, card_filter_P1_mod1 hm1]
  · rw [if_neg (by omega), card_filter_P1_mod2 hm2]

private lemma factorization_P2 {n p L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hL : 3 * n < p ^ (L + 1)) :
    (P2 n).factorization p =
      ∑ j ∈ Icc 1 L, if p ^ j % 3 = 1 then c2 (3 * n) (p ^ j) else c1 (3 * n) (p ^ j) := by
  have hne : ∀ k ∈ range n, 3 * k + 2 ≠ 0 := fun _ _ => by omega
  rw [P2, Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have h1 : ∑ k ∈ range n, (3 * k + 2).factorization p =
      ∑ k ∈ range n, ∑ j ∈ Icc 1 L, if p ^ j ∣ 3 * k + 2 then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact factorization_eq_sum_dvd (by omega) hp (by omega)
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_boole, Nat.cast_id]
  have hnd3 : ¬ 3 ∣ p ^ j := fun h => hp3 ((hp.dvd_iff_eq (by decide)).mp (Nat.prime_three.dvd_of_dvd_pow h))
  have hmod : p ^ j % 3 = 1 ∨ p ^ j % 3 = 2 := by
    have : p ^ j % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
    omega
  rcases hmod with hm1 | hm2
  · rw [if_pos hm1, card_filter_P2_mod1 hm1]
  · rw [if_neg (by omega), card_filter_P2_mod2 hm2]

private lemma factorization_P1_three (n : ℕ) : (P1 n).factorization 3 = 0 := by
  have hne : ∀ k ∈ range n, 3 * k + 1 ≠ 0 := fun _ _ => by omega
  rw [P1, Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro k _
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

private lemma factorization_P2_three (n : ℕ) : (P2 n).factorization 3 = 0 := by
  have hne : ∀ k ∈ range n, 3 * k + 2 ≠ 0 := fun _ _ => by omega
  rw [P2, Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro k _
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

private lemma div_decomp (t q : ℕ) (hq : 0 < q) :
    let m := 3 * t / q
    let k := 30 * (3 * t % q) / q
    k < 30 ∧
      15 * t / q = 5 * m + k / 6 ∧
      18 * t / q = 6 * m + k / 5 ∧
      30 * t / q = 10 * m + k / 3 := by
  set m := 3 * t / q
  set r := 3 * t % q
  set k := 30 * r / q
  have hdm : q * m + r = 3 * t := Nat.div_add_mod (3 * t) q
  have hrlt : r < q := Nat.mod_lt (3 * t) hq
  have hdk : q * k + 30 * r % q = 30 * r := Nat.div_add_mod (30 * r) q
  have hslt : 30 * r % q < q := Nat.mod_lt (30 * r) hq
  have hklt : k < 30 := (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith)
  have h15 : 15 * t / q = 5 * m + k / 6 := by
    have hk6 := Nat.div_add_mod k 6
    have hr6 : k % 6 < 6 := Nat.mod_lt k (by decide)
    have hq6 : q * (6 * (k / 6)) ≤ q * k := Nat.mul_le_mul_left q (by omega)
    apply Nat.div_eq_of_lt_le
    · have : 6 * ((5 * m + k / 6) * q) ≤ 6 * (15 * t) := by
        calc 6 * ((5 * m + k / 6) * q)
            = 30 * (q * m) + q * (6 * (k / 6)) := by ring
          _ ≤ 30 * (q * m) + q * k := by omega
          _ ≤ 30 * (q * m) + 30 * r := by omega
          _ = 30 * (q * m + r) := by ring
          _ = 6 * (15 * t) := by rw [hdm]; ring
      omega
    · have : 6 * (15 * t) < 6 * ((5 * m + k / 6 + 1) * q) := by
        have hle : k + 1 ≤ 6 * (k / 6) + 6 := by omega
        have := Nat.mul_le_mul_left q hle
        calc 6 * (15 * t)
            = 30 * (q * m + r) := by rw [hdm]; ring
          _ = 30 * (q * m) + (q * k + 30 * r % q) := by rw [hdk]; ring
          _ < 30 * (q * m) + q * (6 * (k / 6) + 6) := by linarith
          _ = 6 * ((5 * m + k / 6 + 1) * q) := by ring
      omega
  have h18 : 18 * t / q = 6 * m + k / 5 := by
    have hk5 := Nat.div_add_mod k 5
    have hr5 : k % 5 < 5 := Nat.mod_lt k (by decide)
    have hq5 : q * (5 * (k / 5)) ≤ q * k := Nat.mul_le_mul_left q (by omega)
    apply Nat.div_eq_of_lt_le
    · have : 5 * ((6 * m + k / 5) * q) ≤ 5 * (18 * t) := by
        calc 5 * ((6 * m + k / 5) * q)
            = 30 * (q * m) + q * (5 * (k / 5)) := by ring
          _ ≤ 30 * (q * m) + q * k := by omega
          _ ≤ 30 * (q * m) + 30 * r := by omega
          _ = 30 * (q * m + r) := by ring
          _ = 5 * (18 * t) := by rw [hdm]; ring
      omega
    · have : 5 * (18 * t) < 5 * ((6 * m + k / 5 + 1) * q) := by
        have hle : k + 1 ≤ 5 * (k / 5) + 5 := by omega
        have := Nat.mul_le_mul_left q hle
        calc 5 * (18 * t)
            = 30 * (q * m + r) := by rw [hdm]; ring
          _ = 30 * (q * m) + (q * k + 30 * r % q) := by rw [hdk]; ring
          _ < 30 * (q * m) + q * (5 * (k / 5) + 5) := by linarith
          _ = 5 * ((6 * m + k / 5 + 1) * q) := by ring
      omega
  have h30 : 30 * t / q = 10 * m + k / 3 := by
    have hk3 := Nat.div_add_mod k 3
    have hr3 : k % 3 < 3 := Nat.mod_lt k (by decide)
    have hq3 : q * (3 * (k / 3)) ≤ q * k := Nat.mul_le_mul_left q (by omega)
    apply Nat.div_eq_of_lt_le
    · have : 3 * ((10 * m + k / 3) * q) ≤ 3 * (30 * t) := by
        calc 3 * ((10 * m + k / 3) * q)
            = 30 * (q * m) + q * (3 * (k / 3)) := by ring
          _ ≤ 30 * (q * m) + q * k := by omega
          _ ≤ 30 * (q * m) + 30 * r := by omega
          _ = 30 * (q * m + r) := by ring
          _ = 3 * (30 * t) := by rw [hdm]; ring
      omega
    · have : 3 * (30 * t) < 3 * ((10 * m + k / 3 + 1) * q) := by
        have hle : k + 1 ≤ 3 * (k / 3) + 3 := by omega
        have := Nat.mul_le_mul_left q hle
        calc 3 * (30 * t)
            = 30 * (q * m + r) := by rw [hdm]; ring
          _ = 30 * (q * m) + (q * k + 30 * r % q) := by rw [hdk]; ring
          _ < 30 * (q * m) + q * (3 * (k / 3) + 3) := by linarith
          _ = 3 * ((10 * m + k / 3 + 1) * q) := by ring
      omega
  exact ⟨hklt, h15, h18, h30⟩

private lemma step1_fin :
    ∀ rm < 3, ∀ k < 30,
      (10 * rm + k / 3 + 2) / 3 + (rm + 1) / 3 ≤
        (6 * rm + k / 5 + 2) / 3 + (5 * rm + k / 6 + 1) / 3 + 1 := by
  decide

private lemma step2_fin :
    ∀ rm < 3, ∀ k < 30,
      (10 * rm + k / 3 + 1) / 3 + (rm + 2) / 3 ≤
        (6 * rm + k / 5 + 1) / 3 + (5 * rm + k / 6 + 2) / 3 + 1 := by
  decide

private lemma step1_zero_fin :
    ∀ m < 2, ∀ k < 30, 1 ≤ 6 * m + k / 5 →
      (10 * m + k / 3 + 2) / 3 + (m + 1) / 3 ≤
        (6 * m + k / 5 + 2) / 3 + (5 * m + k / 6 + 1) / 3 := by
  decide

private lemma step2_zero_fin :
    ∀ m < 2, ∀ k < 30, 10 * m + k / 3 < 11 →
      (10 * m + k / 3 + 1) / 3 + (m + 2) / 3 ≤
        (6 * m + k / 5 + 1) / 3 + (5 * m + k / 6 + 2) / 3 := by
  decide

private lemma step1_le_one (t q : ℕ) (hq : 0 < q) :
    c1 (30 * t) q + c2 (3 * t) q ≤ c1 (18 * t) q + c2 (15 * t) q + 1 := by
  obtain ⟨hk, h15, h18, h30⟩ := div_decomp t q hq
  simp only [c1, c2, h15, h18, h30]
  set m := 3 * t / q
  set k := 30 * (3 * t % q) / q
  have hm : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
  have hrm : m % 3 < 3 := Nat.mod_lt m (by decide)
  set qm := m / 3
  set rm := m % 3
  rw [hm]
  have h1 : (10 * (3 * qm + rm) + k / 3 + 2) / 3 = 10 * qm + (10 * rm + k / 3 + 2) / 3 := by omega
  have h2 : (3 * qm + rm + 1) / 3 = qm + (rm + 1) / 3 := by omega
  have h3 : (6 * (3 * qm + rm) + k / 5 + 2) / 3 = 6 * qm + (6 * rm + k / 5 + 2) / 3 := by omega
  have h4 : (5 * (3 * qm + rm) + k / 6 + 1) / 3 = 5 * qm + (5 * rm + k / 6 + 1) / 3 := by omega
  rw [h1, h2, h3, h4]
  have hf := step1_fin rm hrm k hk
  omega

private lemma step2_le_one (t q : ℕ) (hq : 0 < q) :
    c2 (30 * t) q + c1 (3 * t) q ≤ c2 (18 * t) q + c1 (15 * t) q + 1 := by
  obtain ⟨hk, h15, h18, h30⟩ := div_decomp t q hq
  simp only [c1, c2, h15, h18, h30]
  set m := 3 * t / q
  set k := 30 * (3 * t % q) / q
  have hm : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
  have hrm : m % 3 < 3 := Nat.mod_lt m (by decide)
  set qm := m / 3
  set rm := m % 3
  rw [hm]
  have h1 : (10 * (3 * qm + rm) + k / 3 + 1) / 3 = 10 * qm + (10 * rm + k / 3 + 1) / 3 := by omega
  have h2 : (3 * qm + rm + 2) / 3 = qm + (rm + 2) / 3 := by omega
  have h3 : (6 * (3 * qm + rm) + k / 5 + 1) / 3 = 6 * qm + (6 * rm + k / 5 + 1) / 3 := by omega
  have h4 : (5 * (3 * qm + rm) + k / 6 + 2) / 3 = 5 * qm + (5 * rm + k / 6 + 2) / 3 := by omega
  rw [h1, h2, h3, h4]
  have hf := step2_fin rm hrm k hk
  omega

private lemma step1_le_zero (t q : ℕ) (hq : 0 < q) (h1 : q ≤ 18 * t) (h2 : 3 * t < 2 * q) :
    c1 (30 * t) q + c2 (3 * t) q ≤ c1 (18 * t) q + c2 (15 * t) q := by
  obtain ⟨hk, h15, h18, h30⟩ := div_decomp t q hq
  have hm : 3 * t / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have h18ge : 1 ≤ 18 * t / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  simp only [c1, c2, h15, h18, h30] at h18ge ⊢
  exact step1_zero_fin (3 * t / q) hm (30 * (3 * t % q) / q) hk h18ge

private lemma step2_le_zero (t q : ℕ) (hq : 0 < q) (h : 30 * t < 11 * q) :
    c2 (30 * t) q + c1 (3 * t) q ≤ c2 (18 * t) q + c1 (15 * t) q := by
  obtain ⟨hk, h15, h18, h30⟩ := div_decomp t q hq
  have h30lt : 30 * t / q < 11 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have hm : 3 * t / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  simp only [c1, c2, h15, h18, h30] at h30lt ⊢
  exact step2_zero_fin (3 * t / q) hm (30 * (3 * t % q) / q) hk h30lt

private lemma factor_diff_le_log (t p : ℕ) (hp : p.Prime) :
    (P1 (10 * t) * P2 t).factorization p - (P1 (6 * t) * P2 (5 * t)).factorization p ≤
      Nat.log p (30 * t) := by
  by_cases hp3 : p = 3
  · subst hp3
    rw [Nat.factorization_mul (P1_pos _).ne' (P2_pos _).ne', Finsupp.add_apply,
      factorization_P1_three, factorization_P2_three]
    simp
  set L := Nat.log p (30 * t)
  have hL : 30 * t < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt (30 * t)
  rw [Nat.factorization_mul (P1_pos _).ne' (P2_pos _).ne',
      Nat.factorization_mul (P1_pos _).ne' (P2_pos _).ne',
      Finsupp.add_apply, Finsupp.add_apply,
      factorization_P1 (L := L) hp hp3 (by omega),
      factorization_P2 (L := L) hp hp3 (by omega),
      factorization_P1 (L := L) hp hp3 (by omega),
      factorization_P2 (L := L) hp hp3 (by omega)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum :
      ∑ j ∈ Icc 1 L,
          ((if p ^ j % 3 = 1 then c1 (3 * (10 * t)) (p ^ j) else c2 (3 * (10 * t)) (p ^ j)) +
           (if p ^ j % 3 = 1 then c2 (3 * t) (p ^ j) else c1 (3 * t) (p ^ j))) ≤
      ∑ j ∈ Icc 1 L,
          ((if p ^ j % 3 = 1 then c1 (3 * (6 * t)) (p ^ j) else c2 (3 * (6 * t)) (p ^ j)) +
           (if p ^ j % 3 = 1 then c2 (3 * (5 * t)) (p ^ j) else c1 (3 * (5 * t)) (p ^ j)) + 1) := by
    apply Finset.sum_le_sum
    intro j _
    have hqpos : 0 < p ^ j := pow_pos hp.pos j
    by_cases hm : p ^ j % 3 = 1
    · simp only [if_pos hm, show 3 * (10 * t) = 30 * t by ring,
        show 3 * (6 * t) = 18 * t by ring, show 3 * (5 * t) = 15 * t by ring]
      exact step1_le_one t (p ^ j) hqpos
    · simp only [if_neg hm, show 3 * (10 * t) = 30 * t by ring,
        show 3 * (6 * t) = 18 * t by ring, show 3 * (5 * t) = 15 * t by ring]
      exact step2_le_one t (p ^ j) hqpos
  conv_rhs at hsum => rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

private lemma factor_diff_eq_zero_mid (t p : ℕ) (ht : 100 ≤ t) (hp : p.Prime)
    (hlo : 30 * t / 11 < p) (hhi : p ≤ 18 * t) :
    (P1 (10 * t) * P2 t).factorization p - (P1 (6 * t) * P2 (5 * t)).factorization p = 0 := by
  have hp3 : p ≠ 3 := by omega
  have h11 : 30 * t < 11 * p := by omega
  have hsq : 30 * t < p ^ (1 + 1) := by
    have : 30 * t < p ^ 2 := by nlinarith
    exact this
  rw [Nat.factorization_mul (P1_pos _).ne' (P2_pos _).ne',
      Nat.factorization_mul (P1_pos _).ne' (P2_pos _).ne',
      Finsupp.add_apply, Finsupp.add_apply,
      factorization_P1 (L := 1) hp hp3 (by omega),
      factorization_P2 (L := 1) hp hp3 (by omega),
      factorization_P1 (L := 1) hp hp3 (by omega),
      factorization_P2 (L := 1) hp hp3 (by omega)]
  simp only [show Icc 1 1 = {1} from rfl, Finset.sum_singleton, pow_one,
    show 3 * (10 * t) = 30 * t by ring,
    show 3 * (6 * t) = 18 * t by ring,
    show 3 * (5 * t) = 15 * t by ring]
  by_cases hm : p % 3 = 1
  · simp only [if_pos hm]
    have := step1_le_zero t p hp.pos hhi (by omega)
    omega
  · simp only [if_neg hm]
    have := step2_le_zero t p hp.pos h11
    omega

private lemma factor_diff_eq_zero_hi_mod2 (t p : ℕ) (ht : 100 ≤ t) (hp : p.Prime)
    (hlo : 18 * t < p) (hm : p % 3 ≠ 1) :
    (P1 (10 * t) * P2 t).factorization p - (P1 (6 * t) * P2 (5 * t)).factorization p = 0 := by
  have hp3 : p ≠ 3 := by omega
  have hsq : 30 * t < p ^ (1 + 1) := by
    have : 30 * t < p ^ 2 := by nlinarith
    exact this
  rw [Nat.factorization_mul (P1_pos _).ne' (P2_pos _).ne',
      Nat.factorization_mul (P1_pos _).ne' (P2_pos _).ne',
      Finsupp.add_apply, Finsupp.add_apply,
      factorization_P1 (L := 1) hp hp3 (by omega),
      factorization_P2 (L := 1) hp hp3 (by omega),
      factorization_P1 (L := 1) hp hp3 (by omega),
      factorization_P2 (L := 1) hp hp3 (by omega)]
  simp only [show Icc 1 1 = {1} from rfl, Finset.sum_singleton, pow_one, if_neg hm,
    show 3 * (10 * t) = 30 * t by ring,
    show 3 * (6 * t) = 18 * t by ring,
    show 3 * (5 * t) = 15 * t by ring]
  have := step2_le_zero t p hp.pos (by omega)
  omega

private lemma primeFactor_le_30t (t p : ℕ) (hp : p ∈ (P1 (10 * t) * P2 t).primeFactors) :
    p ≤ 30 * t := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  rcases hprime.dvd_mul.mp hdvd with h1 | h2
  · obtain ⟨k, hk, hkp⟩ := (hprime.prime.dvd_finsetProd_iff _).mp h1
    have hk' := Finset.mem_range.mp hk
    have hle := Nat.le_of_dvd (by omega) hkp
    omega
  · obtain ⟨k, hk, hkp⟩ := (hprime.prime.dvd_finsetProd_iff _).mp h2
    have hk' := Finset.mem_range.mp hk
    have hle := Nat.le_of_dvd (by omega) hkp
    omega

private lemma two_thousand_mul_le_pow (m : ℕ) (hm : 16 ≤ m) :
    2000 * m ≤ 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h16 : m = 15
    · subst h16; norm_num
    · have hm16 : 16 ≤ m := by omega
      have hih := ih hm16
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ, mul_comm]
      rw [Nat.succ_sub_one, hpow]
      omega

private lemma growth_contradiction (t : ℕ) (ht : 2 ^ 58 ≤ t) :
    2985984 ^ t * (30 * t + 1) ^ (21 + Nat.sqrt (30 * t)) < 3200000 ^ t := by
  have h12 : 2 * 2985984 ^ 12 ≤ 3200000 ^ 12 := by norm_num
  have hstep : 2 ^ (t / 12) * 2985984 ^ t ≤ 3200000 ^ t := by
    have ht_eq : t = 12 * (t / 12) + t % 12 := (Nat.div_add_mod t 12).symm
    conv_lhs => arg 2; rw [ht_eq]
    conv_rhs => rw [ht_eq]
    rw [pow_add, pow_add, pow_mul, pow_mul]
    calc 2 ^ (t / 12) * ((2985984 ^ 12) ^ (t / 12) * 2985984 ^ (t % 12))
        = (2 * 2985984 ^ 12) ^ (t / 12) * 2985984 ^ (t % 12) := by rw [mul_pow]; ring
      _ ≤ (3200000 ^ 12) ^ (t / 12) * 3200000 ^ (t % 12) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h12 _)
            (Nat.pow_le_pow_left (by norm_num) _)
  suffices hlt : (30 * t + 1) ^ (21 + Nat.sqrt (30 * t)) < 2 ^ (t / 12) by
    calc 2985984 ^ t * (30 * t + 1) ^ (21 + Nat.sqrt (30 * t))
        < 2985984 ^ t * 2 ^ (t / 12) := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 2 ^ (t / 12) * 2985984 ^ t := by ring
      _ ≤ 3200000 ^ t := hstep
  set u := Nat.sqrt (30 * t + 1) + 1
  have hu_gt : 30 * t + 1 < u ^ 2 := by
    have := Nat.lt_succ_sqrt (30 * t + 1)
    simpa [u, sq] using this
  have hsq_le : Nat.sqrt (30 * t) ≤ u :=
    (Nat.sqrt_le_sqrt (by omega)).trans (Nat.le_succ _)
  have hu_ge : 2 ^ 31 ≤ u := by
    by_contra hlt
    have h1 : u - 1 < 2 ^ 31 := by omega
    have h2 : (u - 1) ^ 2 < (2 ^ 31) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
    have h3 : 30 * t + 1 < (u) ^ 2 := hu_gt
    have h4 : u ≤ 2 ^ 31 := by omega
    have h5 : u ^ 2 ≤ (2 ^ 31) ^ 2 := Nat.pow_le_pow_left h4 2
    have h6 : (2 ^ 31 : ℕ) ^ 2 < 30 * 2 ^ 58 + 1 := by norm_num
    omega
  have hu_sq_le : u ^ 2 ≤ 32 * t := by
    have hle : (u - 1) ^ 2 ≤ 30 * t + 1 := by
      simpa [u, sq] using Nat.sqrt_le (30 * t + 1)
    have hu2 : u ^ 2 = (u - 1) ^ 2 + 2 * (u - 1) + 1 := by
      have : u = (u - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have h2u : 2 * (u - 1) + 2 ≤ 2 * t := by
      have : (u - 1) ^ 2 ≤ 30 * t + 1 := hle
      nlinarith
    omega
  set m := Nat.log 2 u + 1
  have hu_lt : u < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) u
  have hpow_le : 2 ^ (m - 1) ≤ u := by
    simpa [m] using Nat.pow_log_le_self 2 (by omega : u ≠ 0)
  have hm_ge : 32 ≤ m := by
    have : 31 ≤ Nat.log 2 u := Nat.le_log_of_pow_le (by decide) hu_ge
    omega
  have h2000 : 2000 * m ≤ u := (two_thousand_mul_le_pow m (by omega)).trans hpow_le
  have hexp : m * (42 + 2 * u) ≤ t / 12 := by
    have h1 : 42 + 2 * u ≤ 3 * u := by omega
    have h2 : m * (42 + 2 * u) ≤ 3 * m * u := by nlinarith
    have h3 : 2000 * (m * (42 + 2 * u)) ≤ 96 * t := by
      calc 2000 * (m * (42 + 2 * u))
          ≤ 2000 * (3 * m * u) := Nat.mul_le_mul_left 2000 h2
        _ = 3 * (2000 * m) * u := by ring
        _ ≤ 3 * u * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 3 h2000)
        _ = 3 * u ^ 2 := by ring
        _ ≤ 3 * (32 * t) := Nat.mul_le_mul_left 3 hu_sq_le
        _ = 96 * t := by ring
    omega
  calc (30 * t + 1) ^ (21 + Nat.sqrt (30 * t))
      ≤ (u ^ 2) ^ (21 + u) :=
        (Nat.pow_le_pow_left hu_gt.le _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
    _ = u ^ (42 + 2 * u) := by rw [← pow_mul]; congr 1; ring
    _ < (2 ^ m) ^ (42 + 2 * u) := Nat.pow_lt_pow_left hu_lt (by omega)
    _ = 2 ^ (m * (42 + 2 * u)) := by rw [← pow_mul]
    _ ≤ 2 ^ (t / 12) := Nat.pow_le_pow_right (by decide) hexp

end OMA.P_oeis_a079390_R1_H2_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a079390_R1_H2_R1_H2_R2.H1 := by
  open OMA.P_oeis_a079390_R1_H2_R1_H2_R2_H1 in
  intro x hx hxp hx3
  by_contra hnone
  push Not at hnone
  set t := x / 30
  have ht58 : 2 ^ 58 ≤ t := by
    have : 2 ^ 64 ≤ x := hx
    omega
  have ht100 : 100 ≤ t := by omega
  set A := P1 (10 * t)
  set B := P2 t
  set C := P1 (6 * t)
  set D := P2 (5 * t)
  set K := ∏ p ∈ (A * B).primeFactors,
    p ^ ((A * B).factorization p - (C * D).factorization p)
  have hAB_pos : 0 < A * B := Nat.mul_pos (P1_pos _) (P2_pos _)
  have hCD_pos : 0 < C * D := Nat.mul_pos (P1_pos _) (P2_pos _)
  have hK_pos : 0 < K :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hdvd : A * B ∣ C * D * K := by
    rw [← Nat.factorization_le_iff_dvd hAB_pos.ne' (Nat.mul_pos hCD_pos hK_pos).ne']
    intro p
    by_cases hp : p ∈ (A * B).primeFactors
    · have hprime := Nat.prime_of_mem_primeFactors hp
      have hK_fac : (A * B).factorization p - (C * D).factorization p ≤ K.factorization p := by
        have hpdvd : p ^ ((A * B).factorization p - (C * D).factorization p) ∣ K :=
          Finset.dvd_prod_of_mem _ hp
        exact (hprime.pow_dvd_iff_le_factorization hK_pos.ne').mp hpdvd
      rw [Nat.factorization_mul hCD_pos.ne' hK_pos.ne', Finsupp.add_apply]
      omega
    · have h0 : (A * B).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
      rw [h0]
      exact Nat.zero_le _
  have hAB_le : A * B ≤ C * D * K := Nat.le_of_dvd (Nat.mul_pos hCD_pos hK_pos) hdvd
  set S0 := (A * B).primeFactors.filter (fun p => p ≤ Nat.sqrt (30 * t))
  set S1 := (A * B).primeFactors.filter (fun p => Nat.sqrt (30 * t) < p ∧ p ≤ 30 * t / 11)
  set S2 := (A * B).primeFactors.filter (fun p => 30 * t / 11 < p ∧ p ≤ 18 * t)
  set S3 := (A * B).primeFactors.filter (fun p => 18 * t < p)
  set f : ℕ → ℕ := fun p => p ^ ((A * B).factorization p - (C * D).factorization p)
  have hK_split : K = (∏ p ∈ S0, f p) * (∏ p ∈ S1, f p) * (∏ p ∈ S2, f p) * (∏ p ∈ S3, f p) := by
    have hunion : (A * B).primeFactors = S0 ∪ S1 ∪ S2 ∪ S3 := by
      ext p
      simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h0 : p ≤ Nat.sqrt (30 * t)
        · exact Or.inl (Or.inl (Or.inl ⟨hp, h0⟩))
        · by_cases h1 : p ≤ 30 * t / 11
          · exact Or.inl (Or.inl (Or.inr ⟨hp, by omega, h1⟩))
          · by_cases h2 : p ≤ 18 * t
            · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
            · exact Or.inr ⟨hp, by omega⟩
      · rintro (((h | h) | h) | h) <;> exact h.1
    have hsqrt_le : Nat.sqrt (30 * t) ≤ 30 * t / 11 := by
      by_contra hgt
      have hsq := Nat.sqrt_le (30 * t)
      have hge : 30 * t / 11 + 1 ≤ Nat.sqrt (30 * t) := by omega
      have hmul : 30 * t < 11 * (30 * t / 11 + 1) := by omega
      nlinarith
    have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S0, S1, Finset.mem_filter] at h1 h2; omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    change ∏ p ∈ (A * B).primeFactors, f p = _
    rw [hunion, Finset.prod_union hd0123, Finset.prod_union hd012, Finset.prod_union hd01]
  have hS0 : ∏ p ∈ S0, f p ≤ (30 * t) ^ (Nat.sqrt (30 * t)) := by
    have hterm : ∀ p ∈ S0, f p ≤ 30 * t := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      have hprime := Nat.prime_of_mem_primeFactors hp'
      have hle := factor_diff_le_log t p hprime
      exact (Nat.pow_le_pow_right hprime.pos hle).trans
        (Nat.pow_log_le_self p (by omega : 30 * t ≠ 0))
    have hcard : S0.card ≤ Nat.sqrt (30 * t) := by
      have hsub : S0 ⊆ Finset.Icc 1 (Nat.sqrt (30 * t)) := by
        intro p hp
        simp only [S0, Finset.mem_filter] at hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp.1).pos, hp.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    calc ∏ p ∈ S0, f p
        ≤ ∏ _p ∈ S0, (30 * t) := Finset.prod_le_prod' hterm
      _ = (30 * t) ^ S0.card := by simp
      _ ≤ (30 * t) ^ (Nat.sqrt (30 * t)) := Nat.pow_le_pow_right (by omega) hcard
  have hS1 : ∏ p ∈ S1, f p ≤ 64 ^ t := by
    have hterm : ∀ p ∈ S1, f p ≤ p := by
      intro p hp
      simp only [S1, Finset.mem_filter] at hp
      have hprime := Nat.prime_of_mem_primeFactors hp.1
      have hsq : 30 * t < p ^ 2 := by
        have := Nat.lt_succ_sqrt (30 * t)
        nlinarith
      have hlog : Nat.log p (30 * t) ≤ 1 := by
        by_contra hgt
        have : p ^ 2 ≤ 30 * t := Nat.pow_le_of_le_log (by omega) (by omega)
        omega
      have hle := (factor_diff_le_log t p hprime).trans hlog
      exact (Nat.pow_le_pow_right hprime.pos hle).trans (by simp)
    have hsub : S1 ⊆ (Finset.Icc 1 (30 * t / 11)).filter Nat.Prime := by
      intro p hp
      simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hprime := Nat.prime_of_mem_primeFactors hp.1
      exact ⟨⟨hprime.pos, hp.2.2⟩, hprime⟩
    calc ∏ p ∈ S1, f p
        ≤ ∏ p ∈ S1, p := Finset.prod_le_prod' hterm
      _ ≤ ∏ p ∈ (Finset.Icc 1 (30 * t / 11)).filter Nat.Prime, p :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
            (Finset.mem_filter.mp hp).2.pos
      _ ≤ 4 ^ (30 * t / 11) := prime_prod_le_four_pow (30 * t / 11)
      _ ≤ 4 ^ (3 * t) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 64 ^ t := by rw [pow_mul]; norm_num
  have hS2 : ∏ p ∈ S2, f p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp only [S2, Finset.mem_filter] at hp
    have hprime := Nat.prime_of_mem_primeFactors hp.1
    change p ^ ((A * B).factorization p - (C * D).factorization p) = 1
    rw [factor_diff_eq_zero_mid t p ht100 hprime hp.2.1 hp.2.2, pow_zero]
  have hS3 : ∏ p ∈ S3, f p ≤ (30 * t) ^ 18 := by
    set S3' := S3.filter (fun p => p % 3 = 1)
    have hprod_eq : ∏ p ∈ S3, f p = ∏ p ∈ S3', f p := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hnot
      simp only [Finset.mem_filter] at hnot
      have hm : p % 3 ≠ 1 := fun h => hnot ⟨hp, h⟩
      simp only [S3, Finset.mem_filter] at hp
      have hprime := Nat.prime_of_mem_primeFactors hp.1
      change p ^ ((A * B).factorization p - (C * D).factorization p) = 1
      rw [factor_diff_eq_zero_hi_mod2 t p ht100 hprime hp.2 hm, pow_zero]
    rw [hprod_eq]
    have hterm : ∀ p ∈ S3', f p ≤ 30 * t := by
      intro p hp
      simp only [S3', S3, Finset.mem_filter] at hp
      have hprime := Nat.prime_of_mem_primeFactors hp.1.1
      have hle := factor_diff_le_log t p hprime
      exact (Nat.pow_le_pow_right hprime.pos hle).trans
        (Nat.pow_log_le_self p (by omega : 30 * t ≠ 0))
    have hsub : S3' ⊆ Finset.Ioc (18 * t) (18 * t + 18) := by
      intro p hp
      simp only [S3', S3, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      have hprime := Nat.prime_of_mem_primeFactors hp.1.1
      have hp_le : p ≤ 30 * t := primeFactor_le_30t t p hp.1.1
      have hp_lt_x : p < x := by
        have hpx : p ≤ x := by omega
        have hpne : p ≠ x := by omega
        omega
      have hbad : 5 * p < 3 * x := hnone p hprime hp.2 hp_lt_x
      exact ⟨hp.1.2, by omega⟩
    have hcard : S3'.card ≤ 18 :=
      (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc])
    calc ∏ p ∈ S3', f p
        ≤ ∏ _p ∈ S3', (30 * t) := Finset.prod_le_prod' hterm
      _ = (30 * t) ^ S3'.card := by simp
      _ ≤ (30 * t) ^ 18 := Nat.pow_le_pow_right (by omega) hcard
  have hK_le : K ≤ 64 ^ t * (30 * t) ^ (18 + Nat.sqrt (30 * t)) := by
    rw [hK_split, hS2, mul_one]
    calc (∏ p ∈ S0, f p) * (∏ p ∈ S1, f p) * (∏ p ∈ S3, f p)
        ≤ (30 * t) ^ (Nat.sqrt (30 * t)) * 64 ^ t * (30 * t) ^ 18 :=
          Nat.mul_le_mul (Nat.mul_le_mul hS0 hS1) hS3
      _ = 64 ^ t * ((30 * t) ^ 18 * (30 * t) ^ (Nat.sqrt (30 * t))) := by ring
      _ = 64 ^ t * (30 * t) ^ (18 + Nat.sqrt (30 * t)) := by rw [pow_add]
  have hlow := factorial_ratio_lower t
  have hcomb :
      C * D * 3200000 ^ t ≤
        C * D * (2985984 ^ t * (30 * t + 1) ^ (21 + Nat.sqrt (30 * t))) := by
    have hpoly :
        (30 * t + 1) * (3 * t + 1) * (10 * t + 1) * (30 * t) ^ (18 + Nat.sqrt (30 * t)) ≤
          (30 * t + 1) ^ (21 + Nat.sqrt (30 * t)) := by
      have h3 : 3 * t + 1 ≤ 30 * t + 1 := by omega
      have h10 : 10 * t + 1 ≤ 30 * t + 1 := by omega
      have h30 : (30 * t) ^ (18 + Nat.sqrt (30 * t)) ≤
          (30 * t + 1) ^ (18 + Nat.sqrt (30 * t)) :=
        Nat.pow_le_pow_left (by omega) _
      calc (30 * t + 1) * (3 * t + 1) * (10 * t + 1) * (30 * t) ^ (18 + Nat.sqrt (30 * t))
          ≤ (30 * t + 1) * (30 * t + 1) * (30 * t + 1) *
              (30 * t + 1) ^ (18 + Nat.sqrt (30 * t)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h10) h30
        _ = (30 * t + 1) ^ 3 * (30 * t + 1) ^ (18 + Nat.sqrt (30 * t)) := by ring
        _ = (30 * t + 1) ^ (21 + Nat.sqrt (30 * t)) := by rw [← pow_add]; congr 1; omega
    have h2985 : (64 : ℕ) ^ t * 46656 ^ t = 2985984 ^ t := by
      rw [← mul_pow]; norm_num
    calc C * D * 3200000 ^ t
        ≤ A * B * (30 * t + 1) * (3 * t + 1) * (10 * t + 1) * 46656 ^ t := hlow
      _ ≤ (C * D * K) * (30 * t + 1) * (3 * t + 1) * (10 * t + 1) * 46656 ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hAB_le)))
      _ ≤ (C * D * (64 ^ t * (30 * t) ^ (18 + Nat.sqrt (30 * t)))) *
            (30 * t + 1) * (3 * t + 1) * (10 * t + 1) * 46656 ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_le))))
      _ = C * D * ((64 ^ t * 46656 ^ t) *
            ((30 * t + 1) * (3 * t + 1) * (10 * t + 1) *
              (30 * t) ^ (18 + Nat.sqrt (30 * t)))) := by ring
      _ = C * D * (2985984 ^ t *
            ((30 * t + 1) * (3 * t + 1) * (10 * t + 1) *
              (30 * t) ^ (18 + Nat.sqrt (30 * t)))) := by rw [h2985]
      _ ≤ C * D * (2985984 ^ t * (30 * t + 1) ^ (21 + Nat.sqrt (30 * t))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpoly)
  have hfinal := Nat.le_of_mul_le_mul_left hcomb hCD_pos
  exact absurd hfinal (not_le.mpr (growth_contradiction t ht58))
