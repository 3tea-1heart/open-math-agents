import OMAStatements.S_mo_70307_c2

open OMA.S_mo_70307_c2
open Finset Filter Topology

namespace OMA.P_mo_70307_c2

/-! ### Section 1: CRT and lower bound on h(n) -/

lemma crt_finset (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (r : ℕ → ℕ) :
    ∃ s : ℕ, ∀ p ∈ P, s ≡ r p [MOD p] := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert p s hp ih =>
    have hp_prime : p.Prime := hP p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨s₀, hs₀⟩ := ih hs_prime
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime := hs_prime q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    let c := Nat.chineseRemainder hcop (r p) s₀
    refine ⟨c.val, fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl | hqs
    · exact c.property.1
    · have hdvd : q ∣ ∏ t ∈ s, t := dvd_prod_of_mem _ hqs
      exact (c.property.2.of_dvd hdvd).trans (hs₀ q hqs)

lemma h_set_nonempty {n : ℕ} (hn : 1 ≤ n) :
    ({m : ℕ | ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) n}).Nonempty := by
  refine ⟨n, fun s => ?_⟩
  let rem := s ^ 2 % n
  have hrem_lt : rem < n := Nat.mod_lt _ (by omega)
  by_cases h0 : rem = 0
  · refine ⟨1, le_rfl, hn, ?_⟩
    have hd : n ∣ s ^ 2 := Nat.dvd_of_mod_eq_zero h0
    rcases hd with ⟨k, hk⟩
    rw [hk, Nat.coprime_comm]
    simpa [Nat.mul_comm] using (Nat.coprime_add_mul_right_right (m := n) (n := 1) (k := k)).mpr
      (Nat.coprime_one_right n)
  · refine ⟨n + 1 - rem, by omega, by omega, ?_⟩
    have hdiv : s ^ 2 + (n + 1 - rem) = 1 + (s ^ 2 / n + 1) * n := by
      have hdm := Nat.div_add_mod (s ^ 2) n
      have hmul : (s ^ 2 / n + 1) * n = n * (s ^ 2 / n) + n := by ring
      dsimp only [rem] at hrem_lt h0 ⊢
      omega
    rw [hdiv, Nat.coprime_comm]
    exact (Nat.coprime_add_mul_right_right (m := n) (n := 1) (k := s ^ 2 / n + 1)).mpr
      (Nat.coprime_one_right n)

lemma lt_h_of_prime_cover {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hP_nonempty : P.Nonempty) (r : ℕ → ℕ)
    (hcover : ∀ i ∈ Icc 1 m, ∃ p ∈ P, p ∣ (r p) ^ 2 + i) :
    m < h (∏ p ∈ P, p) := by
  set n := ∏ p ∈ P, p
  have hn_pos : 1 ≤ n := by
    have : 0 < n := Finset.prod_pos fun p hp => (hP p hp).pos
    omega
  obtain ⟨s, hs⟩ := crt_finset P hP r
  have hmem := Nat.sInf_mem (h_set_nonempty hn_pos)
  obtain ⟨i, hi1, him, hcop⟩ := hmem s
  by_contra hle
  push Not at hle
  have hi_mem : i ∈ Icc 1 m := mem_Icc.mpr ⟨hi1, le_trans him hle⟩
  obtain ⟨p, hpP, hpdvd⟩ := hcover i hi_mem
  have hp_prime := hP p hpP
  have hmod : s ^ 2 + i ≡ (r p) ^ 2 + i [MOD p] := ((hs p hpP).pow 2).add_right i
  have hps : p ∣ s ^ 2 + i := by
    rw [Nat.dvd_iff_mod_eq_zero] at hpdvd ⊢
    exact Eq.trans hmod hpdvd
  have hpn : p ∣ n := dvd_prod_of_mem _ hpP
  have hpgcd : p ∣ Nat.gcd (s ^ 2 + i) n := Nat.dvd_gcd hps hpn
  rw [hcop.gcd_eq_one] at hpgcd
  exact hp_prime.not_dvd_one hpgcd

/-! ### Section 2: Elementary prime bounds (Chebyshev, Mertens, Euler product) -/

lemma log_four_lt_two : Real.log 4 < 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  have h2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  linarith

lemma sum_log_primes_le (x : ℕ) :
    ∑ p ∈ (range (x + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (x : ℝ) := by
  have h1 : ∑ p ∈ (range (x + 1)).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta (x : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    congr 1
  rw [h1]
  have h2 := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg x)
  have h3 := log_four_lt_two
  nlinarith [Nat.cast_nonneg (α := ℝ) x]

lemma primeCounting_le_six_div_log {N : ℕ} (hN : 2 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ 6 * (N : ℝ) / Real.log (N : ℝ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hpi := Chebyshev.pi_le_log4_mul_div hN1
  rw [Nat.floor_natCast] at hpi
  have hlog_sqrt : Real.log (Real.sqrt (N : ℝ)) = Real.log (N : ℝ) / 2 := by
    rw [Real.log_sqrt (by linarith)]
  have hterm1 : Real.log 4 * (N : ℝ) / Real.log (Real.sqrt (N : ℝ)) ≤ 4 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [hlog_sqrt, div_div_eq_mul_div]
    have h4 := log_four_lt_two
    have hN0 : (0 : ℝ) ≤ N := by linarith
    exact div_le_div_of_nonneg_right (by nlinarith) hlog_pos.le
  have hterm2 : Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hlog_le : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have hlogN : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by linarith [hlog_sqrt]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hadd : 4 * (N : ℝ) / Real.log (N : ℝ) + 2 * (N : ℝ) / Real.log (N : ℝ) =
      6 * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

lemma card_primes_Icc_le (N : ℕ) (hN : 2 ≤ N) :
    (((Icc 1 N).filter Nat.Prime).card : ℝ) ≤ 6 * (N : ℝ) / Real.log (N : ℝ) := by
  have hsub : (Icc 1 N).filter Nat.Prime ⊆ (range (N + 1)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hcard : ((range (N + 1)).filter Nat.Prime).card = Nat.primeCounting N := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hle : ((Icc 1 N).filter Nat.Prime).card ≤ Nat.primeCounting N := by
    rw [← hcard]
    exact card_le_card hsub
  exact le_trans (by exact_mod_cast hle) (primeCounting_le_six_div_log hN)

lemma dyadic_sum_inv_prime (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 20 / ((k : ℝ) + 1) := by
  have hterm : ∀ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ) ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
    intro p hp
    simp only [mem_filter, mem_Ico] at hp
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp.1.1)
  calc
    ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
          sum_le_sum hterm
    _ = (((Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (Nat.primeCounting (2 ^ (k + 1)) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
          gcongr
          have hsub : (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime ⊆
              (range (2 ^ (k + 1) + 1)).filter Nat.Prime := by
            intro p hp
            simp only [mem_filter, mem_Ico, mem_range] at hp ⊢
            exact ⟨by omega, hp.2⟩
          have hcard : ((range (2 ^ (k + 1) + 1)).filter Nat.Prime).card =
              Nat.primeCounting (2 ^ (k + 1)) := by
            rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
          exact_mod_cast (hcard ▸ card_le_card hsub)
    _ ≤ (6 * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
          gcongr
          exact primeCounting_le_six_div_log (by
            have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega)
    _ = 12 / (((k : ℝ) + 1) * Real.log 2) := by
          push_cast
          rw [Real.log_pow, pow_succ]
          push_cast
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
    _ ≤ 20 / ((k : ℝ) + 1) := by
          have hlog2 : (0.6 : ℝ) ≤ Real.log 2 := by
            linarith [Real.log_two_gt_d9]
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [div_le_div_iff₀ (by positivity) hk1]
          nlinarith

lemma sum_inv_succ_le_log (L : ℕ) :
    ∑ k ∈ Icc 1 L, (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((L : ℝ) + 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    push_cast
    have hstep' : (1 : ℝ) / ((n : ℝ) + 1 + 1) ≤ Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1) := by
      have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / ((n : ℝ) + 2) by positivity)
      have hneg : Real.log (((n : ℝ) + 1) / ((n : ℝ) + 2)) =
          - Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
        rw [← Real.log_inv, inv_div]
      have hsub : ((n : ℝ) + 1) / ((n : ℝ) + 2) - 1 = - (1 / ((n : ℝ) + 2)) := by
        field_simp; ring
      rw [hneg, hsub] at hle
      rw [Real.log_div (by positivity) (by positivity)] at hle
      have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [h2]
      linarith
    linarith

lemma sum_inv_prime_le {Z : ℕ} (hZ : 3 ≤ Z) :
    ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      20 * Real.log (Real.log (Z : ℝ)) + 40 := by
  let L := Nat.log 2 Z
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hZ_lt : Z < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) Z
  have hsub : (Icc 1 Z).filter Nat.Prime ⊆
      (Icc 1 L).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_biUnion, mem_Ico] at hp ⊢
    refine ⟨Nat.log 2 p, ⟨Nat.le_log_of_pow_le (by norm_num) hp.2.two_le,
      Nat.log_mono_right hp.1.2⟩, ⟨Nat.pow_log_le_self 2 hp.2.ne_zero,
      Nat.lt_pow_succ_log_self (by norm_num) p⟩, hp.2⟩
  have hdisj_dyadic : Set.PairwiseDisjoint (↑(Icc 1 L) : Set ℕ)
      (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_Ico] at hp1 hp2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  have h1 : ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ k ∈ Icc 1 L, ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc
      ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Icc 1 L).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime),
              (1 : ℝ) / (p : ℝ) := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Icc 1 L, ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          sum_biUnion hdisj_dyadic
  have h2 : ∑ k ∈ Icc 1 L, ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      20 * Real.log ((L : ℝ) + 1) := by
    calc
      _ ≤ ∑ k ∈ Icc 1 L, 20 / ((k : ℝ) + 1) :=
        sum_le_sum fun k hk => dyadic_sum_inv_prime k (mem_Icc.mp hk).1
      _ = 20 * ∑ k ∈ Icc 1 L, (1 : ℝ) / ((k : ℝ) + 1) := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
      _ ≤ 20 * Real.log ((L : ℝ) + 1) := by
        gcongr; exact sum_inv_succ_le_log L
  have hL_le : (L : ℝ) ≤ 2 * Real.log (Z : ℝ) := by
    have hpow : (2 : ℝ) ^ L ≤ (Z : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog : (L : ℝ) * Real.log 2 ≤ Real.log (Z : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    have hlog2 : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hlogZ_ge : (1 : ℝ) ≤ Real.log (Z : ℝ) := by
    have h3 : Real.exp 1 ≤ (Z : ℝ) := by
      have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      linarith [show (3 : ℝ) ≤ Z by exact_mod_cast hZ]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Z : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
  have hL1_le : (L : ℝ) + 1 ≤ 3 * Real.log (Z : ℝ) := by linarith
  have hlog_L1 : Real.log ((L : ℝ) + 1) ≤ Real.log (Real.log (Z : ℝ)) + 2 := by
    calc
      Real.log ((L : ℝ) + 1) ≤ Real.log (3 * Real.log (Z : ℝ)) :=
        Real.log_le_log (by positivity) hL1_le
      _ = Real.log 3 + Real.log (Real.log (Z : ℝ)) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 + Real.log (Real.log (Z : ℝ)) := by
        have : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        linarith [log_four_lt_two]
      _ = Real.log (Real.log (Z : ℝ)) + 2 := by ring
  linarith

lemma sum_log_div_sub_one_le {x : ℕ} (hx : 2 ≤ x) :
    ∑ p ∈ (Icc 1 x).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 40 * Real.log (x : ℝ) := by
  let L := Nat.log 2 x
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) hx
  have hsub : (Icc 1 x).filter Nat.Prime ⊆
      (Icc 1 L).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_biUnion, mem_Ico] at hp ⊢
    refine ⟨Nat.log 2 p, ⟨Nat.le_log_of_pow_le (by norm_num) hp.2.two_le,
      Nat.log_mono_right hp.1.2⟩, ⟨Nat.pow_log_le_self 2 hp.2.ne_zero,
      Nat.lt_pow_succ_log_self (by norm_num) p⟩, hp.2⟩
  have hblock : ∀ k ∈ Icc 1 L,
      ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 24 := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have h2k_ge : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk1 : 2 ^ 1 ≤ 2 ^ k)
    have hterm : ∀ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
          Real.log ((2 ^ (k + 1) : ℕ) : ℝ) / (((2 ^ k : ℕ) : ℝ) / 2) := by
      intro p hp
      simp only [mem_filter, mem_Ico] at hp
      have hp_ge : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
      have hp_le : (p : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hp.1.2.le
      have hp1 : ((2 ^ k : ℕ) : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      exact div_le_div₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) hp_le) (by linarith) hp1
    calc
      ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ _p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
              Real.log ((2 ^ (k + 1) : ℕ) : ℝ) / (((2 ^ k : ℕ) : ℝ) / 2) := sum_le_sum hterm
      _ = (((Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) *
            (Real.log ((2 ^ (k + 1) : ℕ) : ℝ) / (((2 ^ k : ℕ) : ℝ) / 2)) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (Nat.primeCounting (2 ^ (k + 1)) : ℝ) *
            (Real.log ((2 ^ (k + 1) : ℕ) : ℝ) / (((2 ^ k : ℕ) : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.log_nonneg (by
                have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
                exact_mod_cast (by omega : 1 ≤ 2 ^ (k + 1)))) (by positivity))
            have hsub' : (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime ⊆
                (range (2 ^ (k + 1) + 1)).filter Nat.Prime := by
              intro p hp
              simp only [mem_filter, mem_Ico, mem_range] at hp ⊢
              exact ⟨by omega, hp.2⟩
            have hcard : ((range (2 ^ (k + 1) + 1)).filter Nat.Prime).card =
                Nat.primeCounting (2 ^ (k + 1)) := by
              rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
            exact_mod_cast (hcard ▸ card_le_card hsub')
      _ ≤ (6 * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) *
            (Real.log ((2 ^ (k + 1) : ℕ) : ℝ) / (((2 ^ k : ℕ) : ℝ) / 2)) := by
            have h2pow : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
            refine mul_le_mul_of_nonneg_right
              (primeCounting_le_six_div_log (by omega))
              (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 ^ (k + 1)))) (by positivity))
      _ = 24 := by
            push_cast
            rw [pow_succ]
            have hlog_ne : Real.log ((2 : ℝ) ^ k * 2) ≠ 0 := by
              refine (Real.log_pos ?_).ne'
              have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              linarith
            have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [hlog_ne, h2k_ne]
            ring
  have hdisj_dyadic : Set.PairwiseDisjoint (↑(Icc 1 L) : Set ℕ)
      (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_Ico] at hp1 hp2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  have h1 : ∑ p ∈ (Icc 1 x).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
      24 * (L : ℝ) := by
    calc
      ∑ p ∈ (Icc 1 x).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ p ∈ (Icc 1 L).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime),
              Real.log (p : ℝ) / ((p : ℝ) - 1) := by
            refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
            simp only [mem_biUnion, mem_filter] at hp
            rcases hp with ⟨_, _, _, hp_prime⟩
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
            exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
      _ = ∑ k ∈ Icc 1 L, ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) - 1) := sum_biUnion hdisj_dyadic
      _ ≤ ∑ _k ∈ Icc 1 L, (24 : ℝ) := sum_le_sum hblock
      _ = 24 * (L : ℝ) := by simp [mul_comm]
  have hL_le : (L : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hlog2 : (0.6 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have h24 : 24 * (Real.log (x : ℝ) / Real.log 2) ≤ 40 * Real.log (x : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  linarith

section
open Classical

lemma sum_smooth_rpow_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => ∀ p, p.Prime → p ∣ n → p ∈ S), (n : ℝ) ^ (-σ) ≤
      ∏ p ∈ S, (1 / (1 - (p : ℝ) ^ (-σ))) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    have hsub : (Icc 1 N).filter (fun n => ∀ p, p.Prime → p ∣ n → p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro n hn
      simp only [mem_filter, mem_Icc, mem_singleton, notMem_empty] at hn ⊢
      by_contra h1
      have hne : n ≠ 1 := h1
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      exact hn.2 p hp hpdvd
    calc
      ∑ n ∈ (Icc 1 N).filter (fun n => ∀ p, p.Prime → p ∣ n → p ∈ (∅ : Finset ℕ)), (n : ℝ) ^ (-σ)
          ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ) ^ (-σ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := hS p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    let A := (Icc 1 N).filter (fun n => ∀ q, q.Prime → q ∣ n → q ∈ s)
    let B := (Icc 1 N).filter (fun n => ∀ q, q.Prime → q ∣ n → q ∈ insert p s)
    let f : ℕ × ℕ → ℕ := fun km => p ^ km.1 * km.2
    have hB_sub : B ⊆ (range (N + 1) ×ˢ A).image f := by
      intro n hn
      simp only [B, mem_filter, mem_Icc] at hn
      let k := n.factorization p
      let m := n / p ^ k
      have hdvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hdvd
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_eq0 : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm_eq0, mul_zero] at hmul
        omega
      have hm_le : m ≤ N := by
        have : 1 ≤ p ^ k := Nat.one_le_pow k p hp_prime.pos
        have : m ≤ p ^ k * m := Nat.le_mul_of_pos_left m this
        omega
      have hk_le : k ≤ N := by
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have hpk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_prime.two_le k
        have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (by omega) hdvd
        omega
      have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp_prime (by omega)
      have hmA : m ∈ A := by
        simp only [A, mem_filter, mem_Icc]
        refine ⟨⟨hm_pos, hm_le⟩, fun q hq hqm => ?_⟩
        have hqn : q ∣ n := hmul ▸ dvd_mul_of_dvd_right hqm _
        rcases mem_insert.mp (hn.2 q hq hqn) with rfl | hqs
        · exact absurd hqm hpm
        · exact hqs
      exact mem_image.mpr ⟨(k, m), mem_product.mpr ⟨mem_range.mpr (by omega), hmA⟩, hmul⟩
    have hpr_lt : (p : ℝ) ^ (-σ) < 1 := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hpr_pos : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by exact_mod_cast hp_prime.pos) _
    have hgeom : ∑ k ∈ range (N + 1), ((p : ℝ) ^ (-σ)) ^ k ≤ 1 / (1 - (p : ℝ) ^ (-σ)) := by
      rw [geom_sum_eq hpr_lt.ne]
      have h1 : 1 - ((p : ℝ) ^ (-σ)) ^ (N + 1) ≤ 1 := by
        have : 0 ≤ ((p : ℝ) ^ (-σ)) ^ (N + 1) := by positivity
        linarith
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right h1 (by linarith)
    rw [prod_insert hp]
    calc
      ∑ n ∈ B, (n : ℝ) ^ (-σ)
          ≤ ∑ n ∈ (range (N + 1) ×ˢ A).image f, (n : ℝ) ^ (-σ) :=
            sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ => by positivity
      _ ≤ ∑ km ∈ range (N + 1) ×ˢ A, ((f km : ℕ) : ℝ) ^ (-σ) :=
            sum_image_le_of_nonneg fun _ _ => by positivity
      _ = ∑ k ∈ range (N + 1), ∑ m ∈ A, (((p ^ k * m : ℕ) : ℝ) ^ (-σ)) := by
            rw [sum_product]
      _ = (∑ k ∈ range (N + 1), ((p : ℝ) ^ (-σ)) ^ k) * (∑ m ∈ A, (m : ℝ) ^ (-σ)) := by
            rw [sum_mul]
            refine sum_congr rfl fun k _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun m _ => ?_
            push_cast
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity),
              mul_comm (k : ℝ) (-σ), Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ (1 / (1 - (p : ℝ) ^ (-σ))) * ∏ q ∈ s, (1 / (1 - (q : ℝ) ^ (-σ))) :=
            mul_le_mul hgeom (ih hs_prime) (sum_nonneg fun _ _ => by positivity)
              (div_nonneg zero_le_one (by linarith))

end

lemma sum_inv_prime_ge {Z : ℕ} (hZ : 2 ≤ Z) :
    Real.log (Real.log ((Z : ℝ) + 1)) - 2 ≤
      ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  classical
  have hharm : ∀ N : ℕ, Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
          1 / ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div (by positivity) hpos.ne']
        have hle := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) by positivity)
        have hsub : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith
  have hfilt : (Icc 1 Z).filter (fun n => ∀ p, p.Prime → p ∣ n →
      p ∈ (Icc 1 Z).filter Nat.Prime) = Icc 1 Z := by
    ext n
    simp only [mem_filter, mem_Icc, and_iff_left_iff_imp]
    intro hn p hp hpdvd
    exact ⟨⟨hp.one_lt.le, le_trans (Nat.le_of_dvd (by omega) hpdvd) hn.2⟩, hp⟩
  have heuler := sum_smooth_rpow_le_prod ((Icc 1 Z).filter Nat.Prime)
    (fun p hp => (mem_filter.mp hp).2) Z (σ := 1) one_pos
  rw [hfilt] at heuler
  have hlhs : ∑ n ∈ Icc 1 Z, (n : ℝ) ^ (-(1 : ℝ)) = ∑ n ∈ Icc 1 Z, (1 : ℝ) / (n : ℝ) := by
    refine sum_congr rfl fun n _ => by rw [Real.rpow_neg_one, one_div]
  rw [hlhs] at heuler
  have hterm : ∀ p ∈ (Icc 1 Z).filter Nat.Prime,
      1 / (1 - (p : ℝ) ^ (-(1 : ℝ))) ≤ Real.exp ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2) := by
    intro p hp
    have hp_prime := (mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    set t : ℝ := 1 / (p : ℝ)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hmul : 1 ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by nlinarith
    have h1 : 1 / (1 - t) ≤ 1 + t + 2 * t ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2 : 1 + t + 2 * t ^ 2 ≤ Real.exp (t + 2 * t ^ 2) := by
      linarith [Real.add_one_le_exp (t + 2 * t ^ 2)]
    have hpow : (p : ℝ) ^ (-(1 : ℝ)) = t := by rw [Real.rpow_neg_one, ← one_div]
    have hsq : 2 * t ^ 2 = 2 / (p : ℝ) ^ 2 := by simp only [t]; ring
    rw [hpow, ← hsq]
    linarith
  have hprod : ∏ p ∈ (Icc 1 Z).filter Nat.Prime, (1 / (1 - (p : ℝ) ^ (-(1 : ℝ)))) ≤
      Real.exp (∑ p ∈ (Icc 1 Z).filter Nat.Prime, ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2)) := by
    rw [Real.exp_sum]
    refine prod_le_prod (fun p hp => ?_) hterm
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    rw [Real.rpow_neg_one]
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact div_nonneg zero_le_one (by linarith)
  have hsum_sq : ∀ N : ℕ, ∑ n ∈ Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
    intro N
    have htel : ∀ n ∈ Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      rw [div_sub_div _ _ (by linarith) (by linarith)]
      rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]
      nlinarith
    have htele_sum : ∀ M : ℕ, 1 ≤ M →
        ∑ n ∈ Icc 2 M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 - 1 / (M : ℝ) := by
      intro M hM
      induction M with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
            ext m; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp), ih (by omega)]
          have hsub1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
          rw [hsub1]; ring
    by_cases hN : 1 ≤ N
    · calc
        ∑ n ∈ Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2
            ≤ ∑ n ∈ Icc 2 N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := sum_le_sum htel
        _ = 1 - 1 / (N : ℝ) := htele_sum N hN
        _ ≤ 1 := by
              have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
              linarith
    · have : N = 0 := by omega
      subst this; simp
  have hp_sq : ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
    have hsub : (Icc 1 Z).filter Nat.Prime ⊆ Icc 2 Z := by
      intro p hp
      simp only [mem_filter, mem_Icc] at hp ⊢
      exact ⟨hp.2.two_le, hp.1.2⟩
    calc
      ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ^ 2
          = 2 * ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
      _ ≤ 2 * ∑ n ∈ Icc 2 Z, (1 : ℝ) / (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * 1 := by gcongr; exact hsum_sq Z
      _ = 2 := by ring
  have hcomb : Real.log ((Z : ℝ) + 1) ≤
      Real.exp (∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) + 2) := by
    calc
      Real.log ((Z : ℝ) + 1) ≤ ∑ n ∈ Icc 1 Z, (1 : ℝ) / (n : ℝ) := hharm Z
      _ ≤ ∏ p ∈ (Icc 1 Z).filter Nat.Prime, (1 / (1 - (p : ℝ) ^ (-(1 : ℝ)))) := heuler
      _ ≤ Real.exp (∑ p ∈ (Icc 1 Z).filter Nat.Prime, ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2)) := hprod
      _ = Real.exp (∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) +
            ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ^ 2) := by rw [sum_add_distrib]
      _ ≤ Real.exp (∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) + 2) := by
            exact Real.exp_le_exp.mpr (by linarith)
  have hlogZ_pos : 0 < Real.log ((Z : ℝ) + 1) := by
    refine Real.log_pos ?_
    have : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
    linarith
  have hlog_le := Real.log_le_log hlogZ_pos hcomb
  rw [Real.log_exp] at hlog_le
  linarith

/-! ### Section 3: Character sum and bad primes bound -/

noncomputable def chi (p u : ℕ) : ℝ :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    (legendreSym p (-(u : ℤ)) : ℝ)
  else 0

lemma chi_abs_le_one (p u : ℕ) : |chi p u| ≤ 1 := by
  unfold chi
  split_ifs with hp
  · haveI : Fact p.Prime := ⟨hp⟩
    by_cases h0 : ((-(u : ℤ) : ℤ) : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff p _).mpr h0]; simp
    · rcases legendreSym.eq_one_or_neg_one p h0 with h1 | h1 <;> simp [h1]
  · simp

lemma chi_sq_le_one (p u : ℕ) : chi p u ^ 2 ≤ 1 := by
  have h := chi_abs_le_one p u
  rw [abs_le] at h
  nlinarith

lemma chi_periodic (p u k : ℕ) : chi p (u + k * p) = chi p u := by
  unfold chi
  split_ifs with hp
  · haveI : Fact p.Prime := ⟨hp⟩
    congr 1
    simp only [legendreSym]
    congr 1
    push_cast
    simp [ZMod.natCast_self]
  · rfl

lemma sum_chi_mul_eq_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (a : ℕ) :
    ∑ u ∈ Ico a (a + p * q), chi p u * chi q u = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  haveI : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have h1 : ∀ u : ℕ, chi p u * chi q u =
      ((quadraticChar (ZMod p) (-(u : ZMod p)) : ℤ) : ℝ) *
      ((quadraticChar (ZMod q) (-(u : ZMod q)) : ℤ) : ℝ) := by
    intro u
    simp only [chi, dif_pos hp, dif_pos hq, legendreSym, Int.cast_neg, Int.cast_natCast]
  simp_rw [h1]
  have hbij : ∑ u ∈ Ico a (a + p * q),
      ((quadraticChar (ZMod p) (-(u : ZMod p)) : ℤ) : ℝ) *
      ((quadraticChar (ZMod q) (-(u : ZMod q)) : ℤ) : ℝ) =
      ∑ x : ZMod (p * q),
        ((quadraticChar (ZMod p) (-(ZMod.castHom (dvd_mul_right p q) (ZMod p) x)) : ℤ) : ℝ) *
        ((quadraticChar (ZMod q) (-(ZMod.castHom (dvd_mul_left q p) (ZMod q) x)) : ℤ) : ℝ) := by
    refine Finset.sum_bij (fun u _ => (u : ZMod (p * q))) ?_ ?_ ?_ ?_
    · intro u _; exact mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [mem_Ico] at hu₁ hu₂
      rw [ZMod.natCast_eq_natCast_iff] at heq
      have hd1 : u₁ - a < p * q := by omega
      have hd2 : u₂ - a < p * q := by omega
      have hmod : (u₁ - a) % (p * q) = (u₂ - a) % (p * q) := by
        have h1' : (u₁ - a) + a = u₁ := Nat.sub_add_cancel hu₁.1
        have h2' : (u₂ - a) + a = u₂ := Nat.sub_add_cancel hu₂.1
        exact Nat.ModEq.add_right_cancel' a (by rwa [h1', h2'])
      rw [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hmod
      omega
    · intro x _
      let r := (x - (a : ZMod (p * q))).val
      refine ⟨a + r, mem_Ico.mpr ⟨by omega, by
        have : r < p * q := ZMod.val_lt _
        omega⟩, ?_⟩
      simp only [Nat.cast_add, r, ZMod.natCast_zmod_val, add_sub_cancel]
    · intro u _
      simp
  rw [hbij]
  let e := ZMod.chineseRemainder hcop
  have hsum_e : ∑ x : ZMod (p * q),
      ((quadraticChar (ZMod p) (-(ZMod.castHom (dvd_mul_right p q) (ZMod p) x)) : ℤ) : ℝ) *
      ((quadraticChar (ZMod q) (-(ZMod.castHom (dvd_mul_left q p) (ZMod q) x)) : ℤ) : ℝ) =
      ∑ xy : ZMod p × ZMod q,
        ((quadraticChar (ZMod p) (-xy.1) : ℤ) : ℝ) *
        ((quadraticChar (ZMod q) (-xy.2) : ℤ) : ℝ) := by
    refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
    rw [← ZMod.natCast_zmod_val x]
    have he_val : e.toEquiv (x.val : ZMod (p * q)) = ((x.val : ZMod p), (x.val : ZMod q)) := by
      change e (x.val : ZMod (p * q)) = _
      rw [map_natCast]
      rfl
    rw [he_val, map_natCast, map_natCast]
  rw [hsum_e, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have hsum_p : ∑ x : ZMod p, ((quadraticChar (ZMod p) (-x) : ℤ) : ℝ) = 0 := by
    have hneg : ∑ x : ZMod p, quadraticChar (ZMod p) (-x) =
        ∑ x : ZMod p, quadraticChar (ZMod p) x :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun _ => rfl
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; exact hp2
    have hz : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 := quadraticChar_sum_zero hchar
    rw [← Int.cast_sum, hneg, hz, Int.cast_zero]
  rw [hsum_p, zero_mul]

lemma abs_sum_Icc_chi_mul_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (m : ℕ) :
    |∑ u ∈ Icc 1 m, chi p u * chi q u| ≤ (p : ℝ) * (q : ℝ) := by
  have hpq_pos : 0 < p * q := mul_pos hp.pos hq.pos
  let d := m / (p * q)
  let r := m % (p * q)
  have hm : m = d * (p * q) + r := (Nat.div_add_mod m (p * q)).symm.trans (by ring)
  have hr : r < p * q := Nat.mod_lt m hpq_pos
  have hblocks : ∀ k : ℕ, ∑ u ∈ Ico 1 (1 + k * (p * q)), chi p u * chi q u = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Ico 1 (1 + (k + 1) * (p * q)) =
          Ico 1 (1 + k * (p * q)) ∪ Ico (1 + k * (p * q)) (1 + k * (p * q) + p * q) := by
        ext u
        simp only [mem_Ico, mem_union]
        have : (k + 1) * (p * q) = k * (p * q) + p * q := by ring
        omega
      have hdisj : Disjoint (Ico 1 (1 + k * (p * q)))
          (Ico (1 + k * (p * q)) (1 + k * (p * q) + p * q)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [mem_Ico] at hu1 hu2
        omega
      rw [hsplit, sum_union hdisj, ih, sum_chi_mul_eq_zero hp hq hp2 hq2 hpq, add_zero]
  have hsplit_m : Icc 1 m = Ico 1 (1 + d * (p * q)) ∪ Ico (1 + d * (p * q)) (m + 1) := by
    ext u
    simp only [mem_Icc, mem_union, mem_Ico]
    omega
  have hdisj_m : Disjoint (Ico 1 (1 + d * (p * q))) (Ico (1 + d * (p * q)) (m + 1)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [mem_Ico] at hu1 hu2
    omega
  rw [hsplit_m, sum_union hdisj_m, hblocks d, zero_add]
  calc
    |∑ u ∈ Ico (1 + d * (p * q)) (m + 1), chi p u * chi q u|
        ≤ ∑ u ∈ Ico (1 + d * (p * q)) (m + 1), |chi p u * chi q u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ Ico (1 + d * (p * q)) (m + 1), (1 : ℝ) := by
          refine sum_le_sum fun u _ => ?_
          rw [abs_mul]
          have h1 := chi_abs_le_one p u
          have h2 := chi_abs_le_one q u
          nlinarith [abs_nonneg (chi p u), abs_nonneg (chi q u)]
    _ = ((Ico (1 + d * (p * q)) (m + 1)).card : ℝ) := by simp
    _ = (r : ℝ) := by
          rw [Nat.card_Ico]
          have : m + 1 - (1 + d * (p * q)) = r := by omega
          rw [this]
    _ ≤ (p : ℝ) * (q : ℝ) := by exact_mod_cast hr.le

lemma sq_sum_chi_le {P U : Finset ℕ} {m z : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ z) (hU : U ⊆ Icc 1 m) :
    (∑ p ∈ P, ∑ u ∈ U, chi p u) ^ 2 ≤
      (U.card : ℝ) * ((P.card : ℝ) * (m : ℝ) + (P.card : ℝ) ^ 2 * (z : ℝ) ^ 2) := by
  rw [Finset.sum_comm]
  have hcs : (∑ u ∈ U, ∑ p ∈ P, chi p u) ^ 2 ≤
      (U.card : ℝ) * ∑ u ∈ U, (∑ p ∈ P, chi p u) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hmono : ∑ u ∈ U, (∑ p ∈ P, chi p u) ^ 2 ≤ ∑ u ∈ Icc 1 m, (∑ p ∈ P, chi p u) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => sq_nonneg _
  have hexpand : ∑ u ∈ Icc 1 m, (∑ p ∈ P, chi p u) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, ∑ u ∈ Icc 1 m, chi p u * chi q u := by
    simp_rw [sq, sum_mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
  have hinner : ∑ p ∈ P, ∑ q ∈ P, ∑ u ∈ Icc 1 m, chi p u * chi q u ≤
      (P.card : ℝ) * (m : ℝ) + (P.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
    have hsplit : ∀ p ∈ P,
        ∑ q ∈ P, ∑ u ∈ Icc 1 m, chi p u * chi q u ≤
          (m : ℝ) + (P.card : ℝ) * (z : ℝ) ^ 2 := by
      intro p hp
      have hp_info := hP p hp
      rw [← add_sum_erase _ _ hp]
      have hdiag : ∑ u ∈ Icc 1 m, chi p u * chi p u ≤ (m : ℝ) := by
        calc
          ∑ u ∈ Icc 1 m, chi p u * chi p u
              ≤ ∑ _u ∈ Icc 1 m, (1 : ℝ) := sum_le_sum fun u _ => by
                rw [← sq]; exact chi_sq_le_one p u
          _ = (m : ℝ) := by simp
      have hoff : ∑ q ∈ P.erase p, ∑ u ∈ Icc 1 m, chi p u * chi q u ≤
          (P.card : ℝ) * (z : ℝ) ^ 2 := by
        calc
          ∑ q ∈ P.erase p, ∑ u ∈ Icc 1 m, chi p u * chi q u
              ≤ ∑ q ∈ P.erase p, (z : ℝ) ^ 2 := by
                refine sum_le_sum fun q hq => ?_
                have hne : p ≠ q := (ne_of_mem_erase hq).symm
                have hq_info := hP q (mem_of_mem_erase hq)
                calc
                  ∑ u ∈ Icc 1 m, chi p u * chi q u
                      ≤ |∑ u ∈ Icc 1 m, chi p u * chi q u| := le_abs_self _
                  _ ≤ (p : ℝ) * (q : ℝ) :=
                      abs_sum_Icc_chi_mul_le hp_info.1 hq_info.1 hp_info.2.1 hq_info.2.1 hne m
                  _ ≤ (z : ℝ) ^ 2 := by
                      have hpz : (p : ℝ) ≤ z := by exact_mod_cast hp_info.2.2
                      have hqz : (q : ℝ) ≤ z := by exact_mod_cast hq_info.2.2
                      nlinarith
          _ = ((P.erase p).card : ℝ) * (z : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (P.card : ℝ) * (z : ℝ) ^ 2 := by
                gcongr
                exact erase_subset p P
      linarith
    calc
      ∑ p ∈ P, ∑ q ∈ P, ∑ u ∈ Icc 1 m, chi p u * chi q u
          ≤ ∑ _p ∈ P, ((m : ℝ) + (P.card : ℝ) * (z : ℝ) ^ 2) := sum_le_sum hsplit
      _ = (P.card : ℝ) * ((m : ℝ) + (P.card : ℝ) * (z : ℝ) ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
      _ = (P.card : ℝ) * (m : ℝ) + (P.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by ring
  calc
    (∑ u ∈ U, ∑ p ∈ P, chi p u) ^ 2
        ≤ (U.card : ℝ) * ∑ u ∈ U, (∑ p ∈ P, chi p u) ^ 2 := hcs
    _ ≤ (U.card : ℝ) * ∑ u ∈ Icc 1 m, (∑ p ∈ P, chi p u) ^ 2 := by gcongr
    _ = (U.card : ℝ) * ∑ p ∈ P, ∑ q ∈ P, ∑ u ∈ Icc 1 m, chi p u * chi q u := by rw [hexpand]
    _ ≤ (U.card : ℝ) * ((P.card : ℝ) * (m : ℝ) + (P.card : ℝ) ^ 2 * (z : ℝ) ^ 2) := by gcongr

def primeCovers (p u : ℕ) : Prop := ∃ s < p, p ∣ s ^ 2 + u

instance instDecidablePredPrimeCovers (p : ℕ) : DecidablePred (primeCovers p) :=
  fun u => by unfold primeCovers; infer_instance

lemma chi_eq_neg_one_of_not_primeCovers {p u : ℕ} (hp : p.Prime) (hnc : ¬ primeCovers p u) :
    chi p u = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [chi, dif_pos hp]
  have hne0 : ((-(u : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    apply hnc
    refine ⟨0, hp.pos, ?_⟩
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add]
    have h0' : ((u : ℤ) : ZMod p) = 0 := by simpa using h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0'
    exact Int.natCast_dvd_natCast.mp h0'
  rcases legendreSym.eq_one_or_neg_one p hne0 with h1 | h1
  · exfalso
    apply hnc
    have hsq : IsSquare ((-(u : ℤ) : ℤ) : ZMod p) :=
      (legendreSym.eq_one_iff p hne0).mp h1
    rcases hsq with ⟨r, hr⟩
    refine ⟨r.val, ZMod.val_lt r, ?_⟩
    have hmod : ((r.val ^ 2 + u : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, sq, ← hr]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hmod
  · exact_mod_cast h1

lemma sum_chi_le_of_bad {p : ℕ} (hp : p.Prime) (U : Finset ℕ)
    (hbad : ((U.filter (primeCovers p)).card : ℝ) < (U.card : ℝ) / 4) :
    ∑ u ∈ U, chi p u ≤ - (U.card : ℝ) / 2 := by
  classical
  have h1 : ∀ u ∈ U, chi p u ≤ 2 * (if primeCovers p u then (1 : ℝ) else 0) - 1 := by
    intro u _
    by_cases hc : primeCovers p u
    · rw [if_pos hc]
      have := (abs_le.mp (chi_abs_le_one p u)).2
      linarith
    · rw [if_neg hc, chi_eq_neg_one_of_not_primeCovers hp hc]
      norm_num
  calc
    ∑ u ∈ U, chi p u
        ≤ ∑ u ∈ U, (2 * (if primeCovers p u then (1 : ℝ) else 0) - 1) := sum_le_sum h1
    _ = 2 * ((U.filter (primeCovers p)).card : ℝ) - (U.card : ℝ) := by
          rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ - (U.card : ℝ) / 2 := by linarith

lemma card_bad_primes_le {P U : Finset ℕ} {m z : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ z) (hU : U ⊆ Icc 1 m)
    (hU_pos : 0 < U.card) (hz : ((z : ℝ) ^ 2) ≤ (U.card : ℝ) / 8) :
    letI := Classical.decPred (fun p => ((U.filter (primeCovers p)).card : ℝ) < (U.card : ℝ) / 4)
    ((P.filter (fun p => ((U.filter (primeCovers p)).card : ℝ) < (U.card : ℝ) / 4)).card : ℝ) ≤
      8 * (m : ℝ) / (U.card : ℝ) := by
  classical
  set B := P.filter (fun p => ((U.filter (primeCovers p)).card : ℝ) < (U.card : ℝ) / 4)
  have hB_info : ∀ p ∈ B, p.Prime ∧ p ≠ 2 ∧ p ≤ z := fun p hp => hP p (mem_of_mem_filter p hp)
  have hU_real : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU_pos
  have hsum_le : ∑ p ∈ B, ∑ u ∈ U, chi p u ≤ - (B.card : ℝ) * ((U.card : ℝ) / 2) := by
    calc
      ∑ p ∈ B, ∑ u ∈ U, chi p u
          ≤ ∑ _p ∈ B, (- (U.card : ℝ) / 2) := sum_le_sum fun p hp =>
            sum_chi_le_of_bad (hB_info p hp).1 U (mem_filter.mp hp).2
      _ = (B.card : ℝ) * (- (U.card : ℝ) / 2) := by rw [sum_const, nsmul_eq_mul]
      _ = - (B.card : ℝ) * ((U.card : ℝ) / 2) := by ring
  have hsq_ge : ((B.card : ℝ) * ((U.card : ℝ) / 2)) ^ 2 ≤ (∑ p ∈ B, ∑ u ∈ U, chi p u) ^ 2 := by
    have hnonneg : 0 ≤ (B.card : ℝ) * ((U.card : ℝ) / 2) := by positivity
    nlinarith
  have hsq_le := sq_sum_chi_le hB_info hU
  have hcomb : ((B.card : ℝ) * ((U.card : ℝ) / 2)) ^ 2 ≤
      (U.card : ℝ) * ((B.card : ℝ) * (m : ℝ) + (B.card : ℝ) ^ 2 * (z : ℝ) ^ 2) :=
    le_trans hsq_ge hsq_le
  by_cases hB0 : B.card = 0
  · simp [hB0]; positivity
  · have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB0
    rw [le_div_iff₀ hU_real]
    have hdiv : (B.card : ℝ) * (U.card : ℝ) / 4 ≤ (m : ℝ) + (B.card : ℝ) * (z : ℝ) ^ 2 := by
      have : (U.card : ℝ) * (B.card : ℝ) * ((B.card : ℝ) * (U.card : ℝ) / 4) ≤
          (U.card : ℝ) * (B.card : ℝ) * ((m : ℝ) + (B.card : ℝ) * (z : ℝ) ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left this (mul_pos hU_real hB_pos)
    nlinarith

/-! ### Section 4: Greedy covering with medium primes -/

lemma exists_good_residue {p : ℕ} (hp : p.Prime) (U : Finset ℕ)
    (hgood : (U.card : ℝ) / 4 ≤ ((U.filter (primeCovers p)).card : ℝ)) :
    ∃ s < p, (U.card : ℝ) / (4 * (p : ℝ)) ≤ ((U.filter (fun u => p ∣ s ^ 2 + u)).card : ℝ) := by
  classical
  have hsub : U.filter (primeCovers p) ⊆
      (range p).biUnion (fun s => U.filter (fun u => p ∣ s ^ 2 + u)) := by
    intro u hu
    simp only [mem_filter, mem_biUnion, mem_range] at hu ⊢
    rcases hu.2 with ⟨s, hsp, hdvd⟩
    exact ⟨s, hsp, hu.1, hdvd⟩
  have hsum_ge : (U.card : ℝ) / 4 ≤
      ∑ s ∈ range p, ((U.filter (fun u => p ∣ s ^ 2 + u)).card : ℝ) := by
    calc
      (U.card : ℝ) / 4 ≤ ((U.filter (primeCovers p)).card : ℝ) := hgood
      _ ≤ (((range p).biUnion (fun s => U.filter (fun u => p ∣ s ^ 2 + u))).card : ℝ) := by
            exact_mod_cast card_le_card hsub
      _ ≤ ∑ s ∈ range p, ((U.filter (fun u => p ∣ s ^ 2 + u)).card : ℝ) := by
            exact_mod_cast card_biUnion_le
  by_contra hall
  push Not at hall
  have hsum_lt : ∑ s ∈ range p, ((U.filter (fun u => p ∣ s ^ 2 + u)).card : ℝ) <
      ∑ _s ∈ range p, (U.card : ℝ) / (4 * (p : ℝ)) := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hp.ne_zero) fun s hs => ?_
    exact hall s (mem_range.mp hs)
  rw [sum_const, card_range, nsmul_eq_mul] at hsum_lt
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : (p : ℝ) * ((U.card : ℝ) / (4 * (p : ℝ))) = (U.card : ℝ) / 4 := by field_simp
  linarith

lemma greedy_cover {P_med U_0 : Finset ℕ} {m y z : ℕ} {T : ℝ}
    (hP : ∀ p ∈ P_med, p.Prime ∧ p ≠ 2 ∧ y < p ∧ p ≤ z)
    (hU0 : U_0 ⊆ Icc 1 m) (hy : 0 < y) (hT : 0 < T)
    (hz : ((z : ℝ) ^ 2) ≤ T / 8)
    (hbad_sum : 8 * (m : ℝ) / (T * (y : ℝ)) ≤ 1)
    (hshrink : (U_0.card : ℝ) * Real.exp (- ((∑ p ∈ P_med, (1 : ℝ) / (p : ℝ)) - 1) / 4) < T) :
    ∃ r : ℕ → ℕ, ((U_0.filter (fun u => ∀ p ∈ P_med, ¬ (p ∣ (r p) ^ 2 + u))).card : ℝ) < T := by
  classical
  have hmain : ∀ k : ℕ, ∀ P_used : Finset ℕ, P_used ⊆ P_med → (P_med \ P_used).card = k →
      ∀ r : ℕ → ℕ,
        ((U_0.filter (fun u => ∀ p ∈ P_used, ¬ (p ∣ (r p) ^ 2 + u))).card : ℝ) ≤
          (U_0.card : ℝ) * Real.exp (- (∑ p ∈ P_used, (1 : ℝ) / (p : ℝ)) / 4) →
      ∃ r' : ℕ → ℕ, ((U_0.filter (fun u => ∀ p ∈ P_med, ¬ (p ∣ (r' p) ^ 2 + u))).card : ℝ) < T := by
    intro k
    induction k with
    | zero =>
      intro P_used hsub hcard r hr
      have heq : P_used = P_med := by
        have hdiff : P_med \ P_used = ∅ := card_eq_zero.mp hcard
        exact subset_antisymm hsub (sdiff_eq_empty_iff_subset.mp hdiff)
      subst heq
      refine ⟨r, lt_of_le_of_lt hr ?_⟩
      have hexp : Real.exp (- (∑ p ∈ P_used, (1 : ℝ) / (p : ℝ)) / 4) ≤
          Real.exp (- ((∑ p ∈ P_used, (1 : ℝ) / (p : ℝ)) - 1) / 4) := by
        apply Real.exp_le_exp.mpr; linarith
      have hU0_nn : (0 : ℝ) ≤ (U_0.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    | succ k ih =>
      intro P_used hsub hcard r hr
      set U := U_0.filter (fun u => ∀ p ∈ P_used, ¬ (p ∣ (r p) ^ 2 + u))
      by_cases hUT : (U.card : ℝ) < T
      · refine ⟨r, lt_of_le_of_lt ?_ hUT⟩
        have hfilt : U_0.filter (fun u => ∀ p ∈ P_med, ¬ (p ∣ (r p) ^ 2 + u)) ⊆ U := by
          intro u hu
          simp only [U, mem_filter] at hu ⊢
          exact ⟨hu.1, fun p hp => hu.2 p (hsub hp)⟩
        exact_mod_cast card_le_card hfilt
      · push Not at hUT
        have hU_pos : 0 < U.card := by
          have : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le hT hUT
          exact_mod_cast this
        have hU_sub : U ⊆ Icc 1 m := subset_trans (filter_subset _ _) hU0
        have hP_info : ∀ p ∈ P_med, p.Prime ∧ p ≠ 2 ∧ p ≤ z := fun p hp =>
          ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.2⟩
        have hgood_exists : ∃ p ∈ P_med \ P_used,
            (U.card : ℝ) / 4 ≤ ((U.filter (primeCovers p)).card : ℝ) := by
          by_contra hall_bad
          push Not at hall_bad
          set B := P_med.filter (fun p => ((U.filter (primeCovers p)).card : ℝ) < (U.card : ℝ) / 4)
          have hdiff_sub : P_med \ P_used ⊆ B := by
            intro p hp
            exact mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hall_bad p hp⟩
          have hB_card := card_bad_primes_le hP_info hU_sub hU_pos (le_trans hz (by linarith))
          have hdiff_sum : ∑ p ∈ P_med \ P_used, (1 : ℝ) / (p : ℝ) ≤ 1 := by
            calc
              ∑ p ∈ P_med \ P_used, (1 : ℝ) / (p : ℝ)
                  ≤ ∑ p ∈ B, (1 : ℝ) / (p : ℝ) :=
                    sum_le_sum_of_subset_of_nonneg hdiff_sub fun _ _ _ => by positivity
              _ ≤ ∑ _p ∈ B, (1 : ℝ) / (y : ℝ) := by
                    refine sum_le_sum fun p hp => ?_
                    have hpy : y < p := (hP p (mem_of_mem_filter p hp)).2.2.1
                    exact one_div_le_one_div_of_le (by exact_mod_cast hy) (by exact_mod_cast hpy.le)
              _ = (B.card : ℝ) / (y : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
              _ ≤ (8 * (m : ℝ) / (U.card : ℝ)) / (y : ℝ) := by gcongr
              _ ≤ (8 * (m : ℝ) / T) / (y : ℝ) := by gcongr
              _ = 8 * (m : ℝ) / (T * (y : ℝ)) := by rw [div_div]
              _ ≤ 1 := hbad_sum
          have hsum_split : ∑ p ∈ P_used, (1 : ℝ) / (p : ℝ) +
              ∑ p ∈ P_med \ P_used, (1 : ℝ) / (p : ℝ) = ∑ p ∈ P_med, (1 : ℝ) / (p : ℝ) := by
            rw [add_comm]
            exact Finset.sum_sdiff hsub
          have hexp : Real.exp (- (∑ p ∈ P_used, (1 : ℝ) / (p : ℝ)) / 4) ≤
              Real.exp (- ((∑ p ∈ P_med, (1 : ℝ) / (p : ℝ)) - 1) / 4) := by
            apply Real.exp_le_exp.mpr; linarith
          have hU0_nn : (0 : ℝ) ≤ (U_0.card : ℝ) := Nat.cast_nonneg _
          have : (U.card : ℝ) < T := lt_of_le_of_lt hr (by nlinarith)
          linarith
        obtain ⟨p, hp_diff, hp_good⟩ := hgood_exists
        have hp_med : p ∈ P_med := (Finset.mem_sdiff.mp hp_diff).1
        have hp_not_used : p ∉ P_used := (Finset.mem_sdiff.mp hp_diff).2
        have hp_prime : p.Prime := (hP p hp_med).1
        obtain ⟨s, _, hs_card⟩ := exists_good_residue hp_prime U hp_good
        let P_used' := insert p P_used
        let r' := Function.update r p s
        have hsub' : P_used' ⊆ P_med := insert_subset hp_med hsub
        have hcard' : (P_med \ P_used').card = k := by
          have hsdiff : P_med \ P_used' = (P_med \ P_used).erase p := by
            ext q; simp only [P_used', Finset.mem_sdiff, mem_insert, mem_erase]; tauto
          rw [hsdiff, card_erase_of_mem hp_diff, hcard]; omega
        have hU'_eq : U_0.filter (fun u => ∀ q ∈ P_used', ¬ (q ∣ (r' q) ^ 2 + u)) =
            U.filter (fun u => ¬ (p ∣ s ^ 2 + u)) := by
          ext u
          simp only [U, P_used', mem_filter, mem_insert]
          constructor
          · rintro ⟨hu0, hall⟩
            refine ⟨⟨hu0, fun q hq => ?_⟩, ?_⟩
            · have hqp : q ≠ p := fun h => hp_not_used (h ▸ hq)
              have := hall q (Or.inr hq)
              simpa [r', hqp] using this
            · simpa [r'] using hall p (Or.inl rfl)
          · rintro ⟨⟨hu0, hall⟩, hnp⟩
            refine ⟨hu0, fun q hq => ?_⟩
            rcases hq with rfl | hq
            · simpa [r'] using hnp
            · have hqp : q ≠ p := fun h => hp_not_used (h ▸ hq)
              simpa [r', hqp] using hall q hq
        have hcard_split : (U.filter (fun u => ¬ (p ∣ s ^ 2 + u))).card +
            (U.filter (fun u => p ∣ s ^ 2 + u)).card = U.card := by
          rw [add_comm]
          exact Finset.card_filter_add_card_filter_not (fun u => p ∣ s ^ 2 + u)
        have hU'_le : ((U_0.filter (fun u => ∀ q ∈ P_used', ¬ (q ∣ (r' q) ^ 2 + u))).card : ℝ) ≤
            (U.card : ℝ) * Real.exp (- (1 : ℝ) / (p : ℝ) / 4) := by
          rw [hU'_eq]
          have hsub_real : ((U.filter (fun u => ¬ (p ∣ s ^ 2 + u))).card : ℝ) =
              (U.card : ℝ) - ((U.filter (fun u => p ∣ s ^ 2 + u)).card : ℝ) := by
            have : ((U.filter (fun u => ¬ (p ∣ s ^ 2 + u))).card : ℝ) +
                ((U.filter (fun u => p ∣ s ^ 2 + u)).card : ℝ) = (U.card : ℝ) := by
              exact_mod_cast hcard_split
            linarith
          have h1 : ((U.filter (fun u => ¬ (p ∣ s ^ 2 + u))).card : ℝ) ≤
              (U.card : ℝ) * (1 - 1 / (4 * (p : ℝ))) := by
            rw [hsub_real]
            have : (U.card : ℝ) * (1 - 1 / (4 * (p : ℝ))) =
                (U.card : ℝ) - (U.card : ℝ) / (4 * (p : ℝ)) := by ring
            linarith
          have h2 : 1 - 1 / (4 * (p : ℝ)) ≤ Real.exp (- (1 : ℝ) / (p : ℝ) / 4) := by
            have := Real.add_one_le_exp (- (1 : ℝ) / (p : ℝ) / 4)
            have heq : - (1 : ℝ) / (p : ℝ) / 4 + 1 = 1 - 1 / (4 * (p : ℝ)) := by ring
            linarith
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        have hhr' : ((U_0.filter (fun u => ∀ q ∈ P_used', ¬ (q ∣ (r' q) ^ 2 + u))).card : ℝ) ≤
            (U_0.card : ℝ) * Real.exp (- (∑ q ∈ P_used', (1 : ℝ) / (q : ℝ)) / 4) := by
          calc
            _ ≤ (U.card : ℝ) * Real.exp (- (1 : ℝ) / (p : ℝ) / 4) := hU'_le
            _ ≤ ((U_0.card : ℝ) * Real.exp (- (∑ q ∈ P_used, (1 : ℝ) / (q : ℝ)) / 4)) *
                  Real.exp (- (1 : ℝ) / (p : ℝ) / 4) := by gcongr
            _ = (U_0.card : ℝ) * Real.exp (- (∑ q ∈ P_used', (1 : ℝ) / (q : ℝ)) / 4) := by
                  rw [mul_assoc, ← Real.exp_add]
                  congr 2
                  rw [sum_insert hp_not_used]
                  ring
        exact ih P_used' hsub' hcard' r' hhr'
  exact hmain P_med.card ∅ (empty_subset _) (by simp) (fun _ => 0) (by simp)

/-! ### Section 5: Finding a fresh prime for each remaining uncovered element -/

lemma card_sq_eq_zmod_prime_pow_le_two {p e : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) (a : ZMod (p ^ e)) (ha : ¬ (p : ℕ) ∣ a.val) :
    (univ.filter (fun y : ZMod (p ^ e) => y ^ 2 = a)).card ≤ 2 := by
  classical
  by_cases hne : (univ.filter (fun y : ZMod (p ^ e) => y ^ 2 = a)).Nonempty
  · obtain ⟨y₁, hy₁⟩ := hne
    have hy₁_eq : y₁ ^ 2 = a := (mem_filter.mp hy₁).2
    have hsub : univ.filter (fun y : ZMod (p ^ e) => y ^ 2 = a) ⊆ {y₁, -y₁} := by
      intro y hy
      have hy_eq : y ^ 2 = a := (mem_filter.mp hy).2
      have hmul0 : (y - y₁) * (y + y₁) = 0 := by
        calc (y - y₁) * (y + y₁) = y ^ 2 - y₁ ^ 2 := by ring
          _ = a - a := by rw [hy_eq, hy₁_eq]
          _ = 0 := sub_self a
      have hdvd_prod : ((p ^ e : ℕ) : ℤ) ∣ ((y.val : ℤ) - (y₁.val : ℤ)) * ((y.val : ℤ) + (y₁.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hmul0
      have hnot_both : ¬ ((p : ℤ) ∣ ((y.val : ℤ) - (y₁.val : ℤ)) ∧
          (p : ℤ) ∣ ((y.val : ℤ) + (y₁.val : ℤ))) := by
        rintro ⟨h1, h2⟩
        have hsum : (p : ℤ) ∣ 2 * (y.val : ℤ) := by
          have : 2 * (y.val : ℤ) = ((y.val : ℤ) - (y₁.val : ℤ)) + ((y.val : ℤ) + (y₁.val : ℤ)) := by ring
          rw [this]; exact dvd_add h1 h2
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hp_dvd_y : (p : ℤ) ∣ (y.val : ℤ) := by
          rcases hp_int.dvd_or_dvd hsum with h2d | hyd
          · exfalso
            have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2d
            have := Nat.le_of_dvd (by norm_num) this
            have := hp.two_le
            omega
          · exact hyd
        have hp_dvd_ysq : (p : ℕ) ∣ y.val ^ 2 := by
          have : p ∣ y.val := Int.natCast_dvd_natCast.mp hp_dvd_y
          exact dvd_pow this (by norm_num)
        have hmod_pe : y.val ^ 2 % p ^ e = a.val := by
          have hcast : ((y.val ^ 2 : ℕ) : ZMod (p ^ e)) = a := by
            push_cast; rw [ZMod.natCast_zmod_val]; exact hy_eq
          have := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast] at this
        have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hp_dvd_a : p ∣ a.val := by
          rw [← hmod_pe]
          exact (Nat.dvd_mod_iff hp_dvd_pe).mpr hp_dvd_ysq
        exact ha hp_dvd_a
      have hcop_or : IsCoprime ((p ^ e : ℕ) : ℤ) ((y.val : ℤ) - (y₁.val : ℤ)) ∨
          IsCoprime ((p ^ e : ℕ) : ℤ) ((y.val : ℤ) + (y₁.val : ℤ)) := by
        push_cast
        by_cases h1 : (p : ℤ) ∣ ((y.val : ℤ) - (y₁.val : ℤ))
        · right
          have h2 : ¬ (p : ℤ) ∣ ((y.val : ℤ) + (y₁.val : ℤ)) := fun h => hnot_both ⟨h1, h⟩
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          exact (hp_int.irreducible.coprime_iff_not_dvd.mpr h2).pow_left
        · left
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          exact (hp_int.irreducible.coprime_iff_not_dvd.mpr h1).pow_left
      rcases hcop_or with hc1 | hc2
      · have hd2 : ((p ^ e : ℕ) : ℤ) ∣ ((y.val : ℤ) + (y₁.val : ℤ)) := hc1.dvd_of_dvd_mul_left hdvd_prod
        have hz2 : y + y₁ = 0 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd2
          push_cast at this
          simpa [ZMod.natCast_zmod_val] using this
        have : y = -y₁ := eq_neg_of_add_eq_zero_left hz2
        simp [this]
      · have hd1 : ((p ^ e : ℕ) : ℤ) ∣ ((y.val : ℤ) - (y₁.val : ℤ)) := hc2.dvd_of_dvd_mul_right hdvd_prod
        have hz1 : y - y₁ = 0 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd1
          push_cast at this
          simpa [ZMod.natCast_zmod_val] using this
        have : y = y₁ := sub_eq_zero.mp hz1
        simp [this]
    exact le_trans (card_le_card hsub) (card_le_two)
  · simp [not_nonempty_iff_eq_empty.mp hne]

lemma count_Icc_dvd_quad_le {p e u c R : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (hpu : ¬ p ∣ u) :
    ((Icc 1 R).filter (fun k => p ^ e ∣ (2 * u * k + c) ^ 2 + u)).card ≤ 2 * (R / p ^ e + 1) := by
  classical
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hcop2u : Nat.Coprime (2 * u) (p ^ e) := by
    refine Nat.Coprime.pow_right e ?_
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (hp.coprime_iff_not_dvd.mpr fun h => hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h) hp.two_le)).symm
    · exact (hp.coprime_iff_not_dvd.mpr hpu).symm
  let S_sol := univ.filter (fun y : ZMod (p ^ e) => y ^ 2 = -(u : ZMod (p ^ e)))
  have hS_card : S_sol.card ≤ 2 := by
    refine card_sq_eq_zmod_prime_pow_le_two hp hp2 he (-(u : ZMod (p ^ e))) ?_
    intro hdiv
    have hcast : (((-(u : ZMod (p ^ e))).val : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hproj : ZMod.castHom hp_dvd_pe (ZMod p) (-(u : ZMod (p ^ e))) = 0 := by
      have : ((-(u : ZMod (p ^ e))).val : ZMod (p ^ e)) = -(u : ZMod (p ^ e)) :=
        ZMod.natCast_zmod_val _
      rw [← this, map_natCast]
      exact hcast
    simp only [map_neg, map_natCast, neg_eq_zero] at hproj
    exact hpu ((ZMod.natCast_eq_zero_iff u p).mp hproj)
  let phi : ℕ → ℕ × ZMod (p ^ e) := fun k => (k / p ^ e, ((2 * u * k + c : ℕ) : ZMod (p ^ e)))
  have hinj : Set.InjOn phi ((Icc 1 R).filter (fun k => p ^ e ∣ (2 * u * k + c) ^ 2 + u)) := by
    intro k₁ _ k₂ _ heq
    have hq : k₁ / p ^ e = k₂ / p ^ e := congrArg Prod.fst heq
    have hr : ((2 * u * k₁ + c : ℕ) : ZMod (p ^ e)) = ((2 * u * k₂ + c : ℕ) : ZMod (p ^ e)) :=
      congrArg Prod.snd heq
    push_cast at hr
    have hr' : ((2 * u : ℕ) : ZMod (p ^ e)) * (k₁ : ZMod (p ^ e)) =
        ((2 * u : ℕ) : ZMod (p ^ e)) * (k₂ : ZMod (p ^ e)) := by
      have := add_right_cancel hr
      simpa [mul_assoc] using this
    have hunit : IsUnit ((2 * u : ℕ) : ZMod (p ^ e)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop2u
    have hk_mod : (k₁ : ZMod (p ^ e)) = (k₂ : ZMod (p ^ e)) := hunit.mul_left_cancel hr'
    have hrem : k₁ % p ^ e = k₂ % p ^ e := by
      have := congrArg ZMod.val hk_mod
      simpa [ZMod.val_natCast] using this
    have h1 := Nat.div_add_mod k₁ (p ^ e)
    have h2 := Nat.div_add_mod k₂ (p ^ e)
    rw [← h1, ← h2, hq, hrem]
  have hmaps : Set.MapsTo phi ↑((Icc 1 R).filter (fun k => p ^ e ∣ (2 * u * k + c) ^ 2 + u))
      ↑((range (R / p ^ e + 1)) ×ˢ S_sol) := by
    intro k hk
    simp only [mem_coe, mem_filter, mem_Icc, mem_product, mem_range, S_sol, mem_univ, true_and, phi] at hk ⊢
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.2), ?_⟩
    have h0 : (((2 * u * k + c) ^ 2 + u : ℕ) : ZMod (p ^ e)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hk.2
    push_cast at h0 ⊢
    exact eq_neg_of_add_eq_zero_left h0
  calc
    ((Icc 1 R).filter (fun k => p ^ e ∣ (2 * u * k + c) ^ 2 + u)).card
        ≤ ((range (R / p ^ e + 1)) ×ˢ S_sol).card := card_le_card_of_injOn phi hmaps hinj
    _ = (R / p ^ e + 1) * S_sol.card := by rw [card_product, card_range]
    _ ≤ (R / p ^ e + 1) * 2 := Nat.mul_le_mul_left _ hS_card
    _ = 2 * (R / p ^ e + 1) := by ring

lemma exists_fresh_prime_for_u {x K u : ℕ} {P_extra : Finset ℕ}
    (hx : 16 ≤ x) (hK_le : 2 * K * x + 2 ≤ x ^ 4)
    (hu1 : 1 ≤ u) (hu2 : u ≤ K * x)
    (hPe : ∀ p ∈ P_extra, p.Prime ∧ x < p)
    (hPe_card : (P_extra.card : ℝ) ≤ (x : ℝ) / (300 * Real.log (x : ℝ))) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ∉ P_extra ∧ p ≤ x ^ 210 ∧ ∃ r : ℕ, p ∣ r ^ 2 + u := by
  classical
  let c : ℕ := if u % 2 = 0 then 1 else 2
  let R : ℕ := x ^ 100
  let f : ℕ → ℕ := fun k => (2 * u * k + c) ^ 2 + u
  let M : ℕ := f R
  have hc_le : c ≤ 2 := by dsimp [c]; split_ifs <;> omega
  have hM_le : M ≤ x ^ 210 := by
    have h1 : 2 * u * R + c ≤ x ^ 104 := by
      have h2u : 2 * u + c ≤ x ^ 4 := by nlinarith
      calc
        2 * u * R + c ≤ (2 * u + c) * R := by
          have : 1 ≤ R := Nat.one_le_pow 100 x (by omega)
          nlinarith
        _ ≤ x ^ 4 * x ^ 100 := Nat.mul_le_mul_right R h2u
        _ = x ^ 104 := by ring
    have hu_le : u ≤ x ^ 4 := by nlinarith
    have hsq : (2 * u * R + c) ^ 2 ≤ x ^ 208 := by
      calc (2 * u * R + c) ^ 2 ≤ (x ^ 104) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = x ^ 208 := by ring
    have hadd : x ^ 208 + x ^ 4 ≤ x ^ 210 := by
      have hx2 : 2 ≤ x ^ 2 := by nlinarith
      have h4 : x ^ 4 ≤ x ^ 208 := Nat.pow_le_pow_right (by omega) (by norm_num)
      calc x ^ 208 + x ^ 4 ≤ x ^ 208 + x ^ 208 := by omega
        _ = 2 * x ^ 208 := by ring
        _ ≤ x ^ 2 * x ^ 208 := Nat.mul_le_mul_right _ hx2
        _ = x ^ 210 := by ring
    exact le_trans (Nat.add_le_add hsq hu_le) hadd
  have hf_odd : ∀ k, ¬ (2 ∣ f k) := by
    intro k
    dsimp [f, c]
    split_ifs with h
    · have hsq : (2 * u * k + 1) ^ 2 = 2 * (2 * u ^ 2 * k ^ 2 + 2 * u * k) + 1 := by ring
      rw [hsq]; omega
    · have hsq : (2 * u * k + 2) ^ 2 = 2 * (2 * u ^ 2 * k ^ 2 + 4 * u * k + 2) := by ring
      rw [hsq]; omega
  have hf_cop_u : ∀ k p, p.Prime → p ∣ u → ¬ (p ∣ f k) := by
    intro k p hp hpu hpf
    have hne2 : p ≠ 2 := by
      intro h2; subst h2; exact hf_odd k hpf
    have hp_dvd_csq : p ∣ c ^ 2 := by
      have h1 : p ∣ 2 * u * k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpu 2) k
      have h2 : f k = (2 * u * k) ^ 2 + 2 * (2 * u * k) * c + c ^ 2 + u := by
        dsimp [f]; ring
      have h3 : p ∣ (2 * u * k) ^ 2 + 2 * (2 * u * k) * c + u :=
        dvd_add (dvd_add (dvd_pow h1 (by norm_num)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 2) c)) hpu
      have h4 : f k = ((2 * u * k) ^ 2 + 2 * (2 * u * k) * c + u) + c ^ 2 := by linarith
      rw [h4] at hpf
      exact (Nat.dvd_add_right h3).mp hpf
    have hp_dvd_c : p ∣ c := hp.dvd_of_dvd_pow hp_dvd_csq
    dsimp [c] at hp_dvd_c
    split_ifs at hp_dvd_c
    · exact hp.not_dvd_one hp_dvd_c
    · exact hne2 (le_antisymm (Nat.le_of_dvd (by norm_num) hp_dvd_c) hp.two_le)
  let B : Finset ℕ := (Icc 1 x).filter Nat.Prime ∪ P_extra
  by_contra hnone
  push Not at hnone
  have hall_in_B : ∀ k ∈ Icc 1 R, ∀ p, p.Prime → p ∣ f k → p ∈ B := by
    intro k hk p hp hpf
    by_cases hpx : p ≤ x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, hpx⟩, hp⟩)
    · push Not at hpx
      by_cases hpP : p ∈ P_extra
      · exact mem_union_right _ hpP
      · exfalso
        have hfk_le : f k ≤ M := by
          dsimp [f, M]
          have hkR : k ≤ R := (mem_Icc.mp hk).2
          have : 2 * u * k + c ≤ 2 * u * R + c := by nlinarith
          have := Nat.pow_le_pow_left this 2
          omega
        have hp_le : p ≤ x ^ 210 := le_trans (Nat.le_of_dvd (by dsimp [f]; omega) hpf) (le_trans hfk_le hM_le)
        exact hnone p hp hpx hpP hp_le (2 * u * k + c) hpf
  set N := ∏ k ∈ Icc 1 R, f k
  have hN_pos : 0 < N := prod_pos fun k _ => by dsimp [f]; omega
  have hN_fac : N = ∏ p ∈ B, p ^ (N.factorization p) := by
    have hsupp : N.factorization.support ⊆ B := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      obtain ⟨k, hk, hpf⟩ := (hp.1.prime.dvd_finset_prod_iff f).mp hp.2.1
      exact hall_in_B k hk p hp.1 hpf
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hN_pos.ne']
    rw [Finsupp.prod]
    exact prod_subset hsupp fun p _ hp' => by
      rw [Finsupp.notMem_support_iff.mp hp', pow_zero]
  have hlog_N_eq : Real.log (N : ℝ) = ∑ p ∈ B, (N.factorization p : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => rw [hN_fac]
    push_cast
    rw [Real.log_prod fun p hp => by
      have hp_prime : p.Prime := by
        rcases mem_union.mp hp with h1 | h2
        · exact (mem_filter.mp h1).2
        · exact (hPe p h2).1
      exact pow_ne_zero _ (by exact_mod_cast hp_prime.ne_zero)]
    refine sum_congr rfl fun p _ => Real.log_pow _ _
  have hfac_bound : ∀ p ∈ B, (N.factorization p : ℝ) * Real.log (p : ℝ) ≤
      2 * (R : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) + 2 * Real.log (M : ℝ) := by
    intro p hpB
    have hp : p.Prime := by
      rcases mem_union.mp hpB with h1 | h2
      · exact (mem_filter.mp h1).2
      · exact (hPe p h2).1
    by_cases hbad_p : p = 2 ∨ p ∣ u
    · have hzero : N.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hdiv
        obtain ⟨k, _, hpf⟩ := (hp.prime.dvd_finset_prod_iff f).mp hdiv
        rcases hbad_p with rfl | hpu
        · exact hf_odd k hpf
        · exact hf_cop_u k p hp hpu hpf
      rw [hzero, Nat.cast_zero, zero_mul]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by dsimp [M, f]; exact_mod_cast (by omega : 1 ≤ (2 * u * R + c) ^ 2 + u)
      have h1 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
      have h2 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
      positivity
    · push Not at hbad_p
      rcases hbad_p with ⟨hp2, hpu⟩
      have hfac_sum : N.factorization p = ∑ k ∈ Icc 1 R, (f k).factorization p := by
        rw [Nat.factorization_prod fun k _ => by dsimp [f]; omega, Finsupp.finset_sum_apply]
      let E := Nat.log p M
      have hfac_k : ∀ k ∈ Icc 1 R, (f k).factorization p =
          ∑ e ∈ Icc 1 E, if p ^ e ∣ f k then 1 else 0 := by
        intro k hk
        have hfk_pos : 0 < f k := by dsimp [f]; omega
        have hfk_le : f k ≤ M := by
          dsimp [f, M]
          have hkR : k ≤ R := (mem_Icc.mp hk).2
          have : 2 * u * k + c ≤ 2 * u * R + c := by nlinarith
          have := Nat.pow_le_pow_left this 2
          omega
        have hvp_le : (f k).factorization p ≤ E := by
          have hdvd : p ^ (f k).factorization p ∣ f k := Nat.ordProj_dvd _ _
          have hle : p ^ (f k).factorization p ≤ M := le_trans (Nat.le_of_dvd hfk_pos hdvd) hfk_le
          exact Nat.le_log_of_pow_le hp.one_lt hle
        have hiff : ∀ e, p ^ e ∣ f k ↔ e ≤ (f k).factorization p := fun e =>
          hp.pow_dvd_iff_le_factorization hfk_pos.ne'
        simp_rw [hiff]
        rw [sum_boole, Nat.cast_id]
        have hfilt : (Icc 1 E).filter (fun e => e ≤ (f k).factorization p) =
            Icc 1 ((f k).factorization p) := by
          ext e; simp only [mem_filter, mem_Icc]; omega
        rw [hfilt, Nat.card_Icc]; omega
      have hvp_sum : (N.factorization p : ℝ) ≤
          ∑ e ∈ Icc 1 E, (2 * (R : ℝ) / ((p : ℝ) ^ e) + 2) := by
        rw [hfac_sum]
        have hswap : (∑ k ∈ Icc 1 R, (f k).factorization p) =
            ∑ e ∈ Icc 1 E, ((Icc 1 R).filter (fun k => p ^ e ∣ f k)).card := by
          calc
            ∑ k ∈ Icc 1 R, (f k).factorization p
                = ∑ k ∈ Icc 1 R, ∑ e ∈ Icc 1 E, if p ^ e ∣ f k then 1 else 0 :=
                  sum_congr rfl hfac_k
            _ = ∑ e ∈ Icc 1 E, ∑ k ∈ Icc 1 R, if p ^ e ∣ f k then 1 else 0 := Finset.sum_comm
            _ = ∑ e ∈ Icc 1 E, ((Icc 1 R).filter (fun k => p ^ e ∣ f k)).card := by
                  refine sum_congr rfl fun e _ => by rw [sum_boole, Nat.cast_id]
        rw [hswap, Nat.cast_sum]
        refine sum_le_sum fun e he => ?_
        have hcnt := count_Icc_dvd_quad_le hp hp2 (mem_Icc.mp he).1 hpu (c := c) (R := R)
        have hdiv_le : ((R / p ^ e : ℕ) : ℝ) ≤ (R : ℝ) / ((p : ℝ) ^ e) := by
          rw [le_div_iff₀ (by exact_mod_cast pow_pos hp.pos e)]
          exact_mod_cast Nat.div_mul_le_self R (p ^ e)
        have hcnt_r : (((Icc 1 R).filter (fun k => p ^ e ∣ f k)).card : ℝ) ≤
            2 * ((R / p ^ e : ℕ) : ℝ) + 2 := by
          exact_mod_cast (show _ ≤ 2 * (R / p ^ e) + 2 by omega)
        have hmul_eq : 2 * ((R : ℝ) / ((p : ℝ) ^ e)) = 2 * (R : ℝ) / ((p : ℝ) ^ e) := by ring
        linarith
      have hgeom_p : ∑ e ∈ Icc 1 E, (1 : ℝ) / ((p : ℝ) ^ e) ≤ 1 / ((p : ℝ) - 1) := by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        have hsum_eq : ∑ e ∈ Icc 1 E, (1 : ℝ) / ((p : ℝ) ^ e) =
            (p : ℝ)⁻¹ * ∑ e ∈ range E, ((p : ℝ)⁻¹) ^ e := by
          rw [mul_sum]
          refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
          · intro e he; simp only [mem_Icc, mem_range] at he ⊢; omega
          · intro e₁ he₁ e₂ he₂ heq; simp only [mem_Icc] at he₁ he₂; omega
          · intro e he; refine ⟨e + 1, mem_Icc.mpr ⟨by omega, by simp [mem_range] at he; omega⟩, by omega⟩
          · intro e he
            have he1 : 1 ≤ e := (mem_Icc.mp he).1
            rw [← pow_succ', show e - 1 + 1 = e by omega, one_div, inv_pow]
        rw [hsum_eq, geom_sum_eq hinv_lt.ne]
        have hnum : 1 - ((p : ℝ)⁻¹) ^ E ≤ 1 := by
          have : 0 ≤ ((p : ℝ)⁻¹) ^ E := by positivity
          linarith
        have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
        calc
          (p : ℝ)⁻¹ * ((((p : ℝ)⁻¹) ^ E - 1) / ((p : ℝ)⁻¹ - 1))
              = (p : ℝ)⁻¹ * ((1 - ((p : ℝ)⁻¹) ^ E) / (1 - (p : ℝ)⁻¹)) := by
                congr 1; rw [← neg_div_neg_eq, neg_sub, neg_sub]
          _ ≤ (p : ℝ)⁻¹ * (1 / (1 - (p : ℝ)⁻¹)) := by gcongr
          _ = 1 / ((p : ℝ) - 1) := by
                have hp0 : (p : ℝ) ≠ 0 := by linarith
                have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
                field_simp
      have hvp_le2 : (N.factorization p : ℝ) ≤ 2 * (R : ℝ) / ((p : ℝ) - 1) + 2 * (E : ℝ) := by
        calc
          (N.factorization p : ℝ)
              ≤ ∑ e ∈ Icc 1 E, (2 * (R : ℝ) / ((p : ℝ) ^ e) + 2) := hvp_sum
          _ = 2 * (R : ℝ) * ∑ e ∈ Icc 1 E, (1 : ℝ) / ((p : ℝ) ^ e) + 2 * (E : ℝ) := by
                rw [sum_add_distrib, mul_sum, sum_const, Nat.card_Icc]
                simp only [add_tsub_cancel_right, nsmul_eq_mul]
                congr 1
                · refine sum_congr rfl fun e _ => by ring
                · ring
          _ ≤ 2 * (R : ℝ) * (1 / ((p : ℝ) - 1)) + 2 * (E : ℝ) := by gcongr
          _ = 2 * (R : ℝ) / ((p : ℝ) - 1) + 2 * (E : ℝ) := by ring
      have hE_log : (E : ℝ) * Real.log (p : ℝ) ≤ Real.log (M : ℝ) := by
        rw [← Real.log_pow]
        have hM_pos : 0 < M := by dsimp [M, f]; omega
        exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) E)
          (by exact_mod_cast Nat.pow_log_le_self p hM_pos.ne')
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      calc
        (N.factorization p : ℝ) * Real.log (p : ℝ)
            ≤ (2 * (R : ℝ) / ((p : ℝ) - 1) + 2 * (E : ℝ)) * Real.log (p : ℝ) := by gcongr
        _ = 2 * (R : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) + 2 * ((E : ℝ) * Real.log (p : ℝ)) := by ring
        _ ≤ 2 * (R : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) + 2 * Real.log (M : ℝ) := by linarith
  have hlog_N_upper : Real.log (N : ℝ) ≤
      2 * (R : ℝ) * (∑ p ∈ B, Real.log (p : ℝ) / ((p : ℝ) - 1)) +
      2 * (B.card : ℝ) * Real.log (M : ℝ) := by
    rw [hlog_N_eq]
    calc
      ∑ p ∈ B, (N.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ B, (2 * (R : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) + 2 * Real.log (M : ℝ)) :=
            sum_le_sum hfac_bound
      _ = 2 * (R : ℝ) * (∑ p ∈ B, Real.log (p : ℝ) / ((p : ℝ) - 1)) +
            2 * (B.card : ℝ) * Real.log (M : ℝ) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
  have hx_real : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
    have : Real.exp 1 ≤ (x : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hsum_B : ∑ p ∈ B, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 41 * Real.log (x : ℝ) := by
    have hdisj : Disjoint ((Icc 1 x).filter Nat.Prime) P_extra := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p ≤ x := (mem_Icc.mp (mem_filter.mp hp1).1).2
      have h2 : x < p := (hPe p hp2).2
      omega
    rw [show B = (Icc 1 x).filter Nat.Prime ∪ P_extra from rfl, sum_union hdisj]
    have h1 := sum_log_div_sub_one_le (by omega : 2 ≤ x)
    have h2 : ∑ p ∈ P_extra, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ Real.log (x : ℝ) := by
      have hterm : ∀ p ∈ P_extra, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 2 * Real.log (x : ℝ) / (x : ℝ) := by
        intro p hp
        have hpx : (x : ℝ) < (p : ℝ) := by exact_mod_cast (hPe p hp).2
        have hp_sub : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        have hstep1 : Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 2 * Real.log (p : ℝ) / (p : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          nlinarith
        have hmono_log_div : Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (x : ℝ) / (x : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          have hlog_sub : Real.log ((p : ℝ) / (x : ℝ)) ≤ (p : ℝ) / (x : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
          rw [Real.log_div (by linarith) (by linarith)] at hlog_sub
          have hlogp_le : Real.log (p : ℝ) ≤ Real.log (x : ℝ) + ((p : ℝ) / (x : ℝ) - 1) := by linarith
          have hx_mul : Real.log (p : ℝ) * (x : ℝ) ≤ Real.log (x : ℝ) * (x : ℝ) + ((p : ℝ) - (x : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hlogp_le (show (0 : ℝ) ≤ (x : ℝ) by linarith)
            have heq : (Real.log (x : ℝ) + ((p : ℝ) / (x : ℝ) - 1)) * (x : ℝ) =
                Real.log (x : ℝ) * (x : ℝ) + ((p : ℝ) - (x : ℝ)) := by field_simp
            linarith
          nlinarith
        have hstep2 : 2 * Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (x : ℝ) / (x : ℝ) := by
          rw [mul_div_assoc, mul_div_assoc]; gcongr
        linarith
      calc
        ∑ p ∈ P_extra, Real.log (p : ℝ) / ((p : ℝ) - 1)
            ≤ ∑ _p ∈ P_extra, (2 * Real.log (x : ℝ) / (x : ℝ)) := sum_le_sum hterm
        _ = (P_extra.card : ℝ) * (2 * Real.log (x : ℝ) / (x : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((x : ℝ) / (300 * Real.log (x : ℝ))) * (2 * Real.log (x : ℝ) / (x : ℝ)) := by gcongr
        _ = 1 / 150 := by field_simp; ring
        _ ≤ Real.log (x : ℝ) := by linarith
    linarith
  have hB_card : (B.card : ℝ) ≤ 2 * (x : ℝ) := by
    have h1 : B.card ≤ ((Icc 1 x).filter Nat.Prime).card + P_extra.card := card_union_le _ _
    have h2 : ((Icc 1 x).filter Nat.Prime).card ≤ x := by
      calc ((Icc 1 x).filter Nat.Prime).card ≤ (Icc 1 x).card := card_le_card (filter_subset _ _)
        _ = x := by simp
    have h3 : (P_extra.card : ℝ) ≤ (x : ℝ) := by
      calc (P_extra.card : ℝ) ≤ (x : ℝ) / (300 * Real.log (x : ℝ)) := hPe_card
        _ ≤ (x : ℝ) / 1 := by gcongr; nlinarith
        _ = (x : ℝ) := div_one _
    have h1r : (B.card : ℝ) ≤ (((Icc 1 x).filter Nat.Prime).card : ℝ) + (P_extra.card : ℝ) := by
      exact_mod_cast h1
    have h2r : (((Icc 1 x).filter Nat.Prime).card : ℝ) ≤ (x : ℝ) := by exact_mod_cast h2
    linarith
  have hlog_M : Real.log (M : ℝ) ≤ 210 * Real.log (x : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M, f]; exact_mod_cast (by omega : 0 < (2 * u * R + c) ^ 2 + u)
    calc Real.log (M : ℝ) ≤ Real.log (((x ^ 210 : ℕ) : ℝ)) := Real.log_le_log hM_pos (by exact_mod_cast hM_le)
      _ = 210 * Real.log (x : ℝ) := by push_cast; rw [Real.log_pow]; norm_num
  have hlog_N_lower : 99 * (R : ℝ) * Real.log (x : ℝ) ≤ Real.log (N : ℝ) := by
    have hN_ge2 : (x ^ 200) ^ (R / 2) ≤ N := by
      have hsub : Icc (R - R / 2 + 1) R ⊆ Icc 1 R := by
        intro k hk; simp only [mem_Icc] at hk ⊢; omega
      have hcard_half : (Icc (R - R / 2 + 1) R).card = R / 2 := by
        rw [Nat.card_Icc]; omega
      have hterm : ∀ k ∈ Icc (R - R / 2 + 1) R, x ^ 200 ≤ f k := by
        intro k hk
        simp only [mem_Icc] at hk
        have h2k : R ≤ 2 * k := by omega
        have hfk_ge : R ^ 2 ≤ f k := by
          dsimp [f]
          have : R ≤ 2 * u * k + c := by nlinarith
          have := Nat.pow_le_pow_left this 2
          omega
        have : x ^ 200 = R ^ 2 := by dsimp [R]; ring
        omega
      calc
        (x ^ 200) ^ (R / 2) = ∏ _k ∈ Icc (R - R / 2 + 1) R, x ^ 200 := by
              rw [prod_const, hcard_half]
        _ ≤ ∏ k ∈ Icc (R - R / 2 + 1) R, f k := prod_le_prod' hterm
        _ ≤ ∏ k ∈ Icc 1 R, f k := prod_le_prod_of_subset_of_one_le' hsub fun k _ _ => by
              dsimp [f]; omega
    have hlog_ge := Real.log_le_log (by positivity) (show (((x ^ 200) ^ (R / 2) : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast hN_ge2)
    push_cast at hlog_ge
    rw [Real.log_pow, Real.log_pow] at hlog_ge
    have hR_half : (R : ℝ) - 1 ≤ 2 * ((R / 2 : ℕ) : ℝ) := by
      have : R - 1 ≤ 2 * (R / 2) := by omega
      have hR1 : 1 ≤ R := Nat.one_le_pow 100 x (by omega)
      have : ((R - 1 : ℕ) : ℝ) ≤ ((2 * (R / 2) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hR1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
      exact this
    have hR_big : (100 : ℝ) ≤ (R : ℝ) := by
      have : 16 ^ 2 ≤ x ^ 100 := le_trans (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_right (by omega) (by norm_num))
      exact_mod_cast (by omega : 100 ≤ R)
    nlinarith
  have hBx_small : 2 * (B.card : ℝ) * Real.log (M : ℝ) ≤ 10 * (R : ℝ) * Real.log (x : ℝ) := by
    have hx_le_R : 84 * (x : ℝ) ≤ (R : ℝ) := by
      have : 84 * x ≤ x ^ 100 := by
        have hx2 : 84 ≤ x ^ 2 := by nlinarith
        calc 84 * x ≤ x ^ 2 * x := Nat.mul_le_mul_right x hx2
          _ = x ^ 3 := by ring
          _ ≤ x ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast this
    have hBM : 2 * (B.card : ℝ) * Real.log (M : ℝ) ≤ 840 * (x : ℝ) * Real.log (x : ℝ) := by
      have hB_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      have hM_nn : (0 : ℝ) ≤ Real.log (M : ℝ) := Real.log_nonneg (by
        dsimp [M, f]; exact_mod_cast (by omega : 1 ≤ (2 * u * R + c) ^ 2 + u))
      nlinarith only [hB_card, hlog_M, hB_nn, hM_nn, hx_real, hlogx_pos]
    nlinarith only [hBM, hx_le_R, hlogx_pos]
  have hRHS_le : Real.log (N : ℝ) ≤ 92 * (R : ℝ) * Real.log (x : ℝ) := by
    have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlog_N_upper, hsum_B, hBx_small, hR_nn]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < x) 100
  nlinarith only [hlog_N_lower, hRHS_le, hR_pos, hlogx_pos]

lemma cover_remaining_set {x K : ℕ} (U_rem : Finset ℕ)
    (hx : 16 ≤ x) (hK_le : 2 * K * x + 2 ≤ x ^ 4)
    (hU_sub : ∀ u ∈ U_rem, 1 ≤ u ∧ u ≤ K * x)
    (hU_card : (U_rem.card : ℝ) ≤ (x : ℝ) / (300 * Real.log (x : ℝ))) :
    ∃ (P_extra : Finset ℕ) (r_extra : ℕ → ℕ),
      (∀ p ∈ P_extra, p.Prime ∧ x < p ∧ p ≤ x ^ 210) ∧
      P_extra.card ≤ U_rem.card ∧
      (∀ u ∈ U_rem, ∃ p ∈ P_extra, p ∣ (r_extra p) ^ 2 + u) := by
  classical
  induction U_rem using Finset.induction_on with
  | empty => exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
  | insert u s hu ih =>
    have hs_sub : ∀ v ∈ s, 1 ≤ v ∧ v ≤ K * x := fun v hv => hU_sub v (mem_insert_of_mem hv)
    have hs_card : (s.card : ℝ) ≤ (x : ℝ) / (300 * Real.log (x : ℝ)) := by
      have : (s.card : ℝ) ≤ ((insert u s).card : ℝ) := by
        exact_mod_cast card_le_card (subset_insert u s)
      linarith
    obtain ⟨P_extra, r_extra, hPe, hPe_card, hPe_cov⟩ := ih hs_sub hs_card
    have hPe_card_r : (P_extra.card : ℝ) ≤ (x : ℝ) / (300 * Real.log (x : ℝ)) :=
      le_trans (by exact_mod_cast hPe_card) hs_card
    have hu_bounds := hU_sub u (mem_insert_self u s)
    obtain ⟨p, hp, hpx, hp_not_in, hp_le, r_u, hpu⟩ :=
      exists_fresh_prime_for_u hx hK_le hu_bounds.1 hu_bounds.2
        (fun q hq => ⟨(hPe q hq).1, (hPe q hq).2.1⟩) hPe_card_r
    refine ⟨insert p P_extra, Function.update r_extra p r_u, ?_, ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hp, hpx, hp_le⟩
      · exact hPe q hq
    · rw [card_insert_of_notMem hp_not_in, card_insert_of_notMem hu]
      omega
    · intro v hv
      rcases mem_insert.mp hv with rfl | hvs
      · exact ⟨p, mem_insert_self p P_extra, by simpa using hpu⟩
      · obtain ⟨q, hqP, hqv⟩ := hPe_cov v hvs
        have hqp : q ≠ p := fun h => hp_not_in (h ▸ hqP)
        exact ⟨q, mem_insert_of_mem hqP, by simpa [hqp] using hqv⟩

/-! ### Section 6: Asymptotic assembly and main disproof -/

lemma eventually_disproof_params (K : ℕ) (hK : 10 ≤ K) :
    ∃ x : ℕ,
      let y := Nat.floor ((Real.log (x : ℝ)) ^ 2)
      let z := Nat.floor (Real.exp (Real.log (x : ℝ) / (200 * Real.log (Real.log (x : ℝ)))))
      let T := (x : ℝ) / (300 * Real.log (x : ℝ))
      16 ≤ x ∧ K ≤ y ∧ 6 ≤ y ∧ y < z ∧ z < x ∧ 2 * K * x + 2 ≤ x ^ 4 ∧
      ((z : ℝ) ^ 2) ≤ T / 8 ∧
      8 * ((K * x : ℕ) : ℝ) / (T * (y : ℝ)) ≤ 1 ∧
      ((K * x : ℕ) : ℝ) * Real.exp (- (Real.log (x : ℝ)) / Real.log (z : ℝ) +
          2 * Real.exp 1 * (20 * Real.log (Real.log (z : ℝ)) + 40)) ≤
        ((K * x : ℕ) : ℝ) / Real.log (x : ℝ) ∧
      (7 * ((K * x : ℕ) : ℝ) / Real.log (x : ℝ)) *
          Real.exp (- ((Real.log (Real.log ((z : ℝ) + 1)) - 2) -
            (20 * Real.log (Real.log (y : ℝ)) + 40) - 1) / 4) < T := by
  let L : ℕ → ℝ := fun x => Real.log (x : ℝ)
  let LL : ℕ → ℝ := fun x => Real.log (L x)
  let LLL : ℕ → ℝ := fun x => Real.log (LL x)
  let y : ℕ → ℕ := fun x => Nat.floor ((L x) ^ 2)
  let z : ℕ → ℕ := fun x => Nat.floor (Real.exp (L x / (200 * LL x)))
  let T : ℕ → ℝ := fun x => (x : ℝ) / (300 * L x)
  have hL_top : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL_top : Tendsto LL atTop atTop := Real.tendsto_log_atTop.comp hL_top
  have hLLL_top : Tendsto LLL atTop atTop := Real.tendsto_log_atTop.comp hLL_top
  -- Basic growth of x, y, z
  have h1 : ∀ᶠ x : ℕ in atTop, 16 ≤ x := eventually_ge_atTop 16
  have h2 : ∀ᶠ x : ℕ in atTop, 2 * K * x + 2 ≤ x ^ 4 := by
    filter_upwards [eventually_ge_atTop (2 * K + 3)] with x hx
    have : 2 * K * x + 2 ≤ (2 * K + 2) * x := by nlinarith
    have h2' : 2 * K + 2 ≤ x ^ 3 := by
      calc 2 * K + 2 ≤ x := by omega
        _ = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 2 * K * x + 2 ≤ (2 * K + 2) * x := this
      _ ≤ x ^ 3 * x := Nat.mul_le_mul_right x h2'
      _ = x ^ 4 := by ring
  have h3 : ∀ᶠ x : ℕ in atTop, K ≤ y x ∧ 6 ≤ y x ∧ (L x) ^ 2 / 2 ≤ (y x : ℝ) := by
    have hL2 : Tendsto (fun x : ℕ => (L x) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL_top
    filter_upwards [hL2.eventually_ge_atTop (max (K : ℝ) 6 + 2)] with x hx
    have hfl := Nat.lt_floor_add_one ((L x) ^ 2)
    have hge : max (K : ℝ) 6 + 1 ≤ (y x : ℝ) := by linarith
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast (le_trans (le_max_left _ _) (by linarith : max (K : ℝ) 6 ≤ (y x : ℝ)))
    · exact_mod_cast (le_trans (le_max_right _ _) (by linarith : max (K : ℝ) 6 ≤ (y x : ℝ)))
    · linarith [le_max_right (K : ℝ) 6]
  -- log(log t) / log t -> 0 and (log t) / t^(1/4) -> 0
  have hlog_div_rpow : Tendsto (fun t : ℝ => Real.log t / t ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hLL_div_L4 : Tendsto (fun x : ℕ => LL x / (L x) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    hlog_div_rpow.comp hL_top
  have hlog_div_id : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.congr
      (fun t => by simp)
  have hLLL_div_LL : Tendsto (fun x : ℕ => LLL x / LL x) atTop (𝓝 0) :=
    hlog_div_id.comp hLL_top
  have hL_div_x4 : Tendsto (fun x : ℕ => L x / (x : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    hlog_div_rpow.comp tendsto_natCast_atTop_atTop
  have h4 : ∀ᶠ x : ℕ in atTop, y x < z x ∧ z x < x ∧
      Real.log (z x : ℝ) ≤ L x / (200 * LL x) := by
    have hLL_ge : ∀ᶠ x : ℕ in atTop, 10 ≤ LL x := hLL_top.eventually_ge_atTop 10
    have hL_ge : ∀ᶠ x : ℕ in atTop, 100 ≤ L x := hL_top.eventually_ge_atTop 100
    have hsmall : ∀ᶠ x : ℕ in atTop, LL x / (L x) ^ (1 / 4 : ℝ) < 1 / 1000 :=
      hLL_div_L4.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [h1, h3, hLL_ge, hL_ge, hsmall] with x hx1 hx3 hLL hL hsm
    have hL_pos : 0 < L x := by linarith
    have hL4_pos : 0 < (L x) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    have hLL_lt : LL x < (L x) ^ (1 / 4 : ℝ) / 1000 := by
      have := (div_lt_iff₀ hL4_pos).mp hsm; linarith
    have hsqrt_le : (L x) ^ (1 / 4 : ℝ) * (L x) ^ (1 / 4 : ℝ) = (L x) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hL_sq : (L x) ^ (1 / 2 : ℝ) * (L x) ^ (1 / 2 : ℝ) = L x := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have h200 : 200 * LL x * (2 * LL x + 2) < L x := by
      have h1' : 200 * LL x < (L x) ^ (1 / 4 : ℝ) := by linarith
      have h2' : 2 * LL x + 2 < (L x) ^ (1 / 4 : ℝ) := by
        have : (1 : ℝ) < (L x) ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
        linarith
      have h3' : (L x) ^ (1 / 2 : ℝ) ≤ L x := by
        have : (1 : ℝ) ≤ (L x) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith
      nlinarith
    have hexp_gt : (L x) ^ 2 + 1 < Real.exp (L x / (200 * LL x)) := by
      have hlog_y : Real.log ((L x) ^ 2 + 1) ≤ 2 * LL x + 2 := by
        have hle : (L x) ^ 2 + 1 ≤ 2 * (L x) ^ 2 := by nlinarith
        calc Real.log ((L x) ^ 2 + 1) ≤ Real.log (2 * (L x) ^ 2) :=
              Real.log_le_log (by positivity) hle
          _ = Real.log 2 + Real.log ((L x) ^ 2) := Real.log_mul (by norm_num) (by positivity)
          _ = Real.log 2 + 2 * LL x := by rw [Real.log_pow]; ring
          _ ≤ 2 * LL x + 2 := by linarith [log_four_lt_two, Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 4 by norm_num)]
      rw [← Real.log_lt_iff_lt_exp (by positivity)]
      have hdiv_gt : 2 * LL x + 2 < L x / (200 * LL x) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      linarith
    have hyz : y x < z x := by
      have h1' : (y x : ℝ) ≤ (L x) ^ 2 := Nat.floor_le (by positivity)
      have h2' : Real.exp (L x / (200 * LL x)) < (z x : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3' : (y x : ℝ) < (z x : ℝ) := by linarith
      exact_mod_cast h3'
    have hzx : z x < x := by
      have h1' : (z x : ℝ) ≤ Real.exp (L x / (200 * LL x)) := Nat.floor_le (Real.exp_pos _).le
      have h2' : L x / (200 * LL x) < L x := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      have h3' : Real.exp (L x / (200 * LL x)) < (x : ℝ) := by
        calc Real.exp (L x / (200 * LL x)) < Real.exp (L x) := Real.exp_lt_exp.mpr h2'
          _ = (x : ℝ) := Real.exp_log (by exact_mod_cast (by omega : 0 < x))
      exact_mod_cast (lt_of_le_of_lt h1' h3')
    have hlogz : Real.log (z x : ℝ) ≤ L x / (200 * LL x) := by
      have hz_pos : (0 : ℝ) < (z x : ℝ) := by exact_mod_cast (show 0 < z x by omega)
      calc Real.log (z x : ℝ) ≤ Real.log (Real.exp (L x / (200 * LL x))) :=
            Real.log_le_log hz_pos (Nat.floor_le (Real.exp_pos _).le)
        _ = L x / (200 * LL x) := Real.log_exp _
    exact ⟨hyz, hzx, hlogz⟩
  have h5 : ∀ᶠ x : ℕ in atTop, ((z x : ℝ) ^ 2) ≤ T x / 8 := by
    have hLL_ge : ∀ᶠ x : ℕ in atTop, 10 ≤ LL x := hLL_top.eventually_ge_atTop 10
    have hsmall : ∀ᶠ x : ℕ in atTop, L x / (x : ℝ) ^ (1 / 4 : ℝ) < 1 / 2400 :=
      hL_div_x4.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [h1, hLL_ge, hsmall] with x hx1 hLL hsm
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hL_pos : 0 < L x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hz_le : (z x : ℝ) ^ 2 ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h1' : (z x : ℝ) ≤ Real.exp (L x / (200 * LL x)) := Nat.floor_le (Real.exp_pos _).le
      have h2' : 2 * (L x / (200 * LL x)) ≤ (1 / 4 : ℝ) * L x := by
        have : 2 / (200 * LL x) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have heq : 2 * (L x / (200 * LL x)) = (2 / (200 * LL x)) * L x := by ring
        rw [heq]; nlinarith
      calc (z x : ℝ) ^ 2 ≤ (Real.exp (L x / (200 * LL x))) ^ 2 := by gcongr
        _ = Real.exp (2 * (L x / (200 * LL x))) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp ((1 / 4 : ℝ) * L x) := Real.exp_le_exp.mpr h2'
        _ = (x : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    have hx4_pos : 0 < (x : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hL_lt : 2400 * L x < (x : ℝ) ^ (1 / 4 : ℝ) := by
      have := (div_lt_iff₀ hx4_pos).mp hsm; linarith
    have hx_ge : (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) := by
      rw [← Real.rpow_add hx_pos]
      have : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 := by norm_num
      rw [this]
      calc (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
        _ = (x : ℝ) := Real.rpow_one _
    have hT8 : T x / 8 = (x : ℝ) / (2400 * L x) := by dsimp [T]; ring
    rw [hT8, le_div_iff₀ (by positivity)]
    nlinarith
  have h6 : ∀ᶠ x : ℕ in atTop, 8 * ((K * x : ℕ) : ℝ) / (T x * (y x : ℝ)) ≤ 1 := by
    filter_upwards [h1, h3, hL_top.eventually_ge_atTop (4800 * (K : ℝ) + 1)] with x hx1 hx3 hL
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hL_pos : 0 < L x := by linarith [show (0 : ℝ) ≤ 4800 * (K : ℝ) by positivity]
    have hy_pos : (0 : ℝ) < (y x : ℝ) := by exact_mod_cast (show 0 < y x by omega)
    have hT_pos : 0 < T x := by dsimp [T]; positivity
    rw [div_le_one (mul_pos hT_pos hy_pos)]
    dsimp [T]
    push_cast
    have : (x : ℝ) / (300 * L x) * (y x : ℝ) ≥ (x : ℝ) / (300 * L x) * ((L x) ^ 2 / 2) := by
      gcongr; exact hx3.2.2
    have heq : (x : ℝ) / (300 * L x) * ((L x) ^ 2 / 2) = (x : ℝ) * L x / 600 := by
      field_simp; ring
    rw [heq] at this
    nlinarith
  have h7 : ∀ᶠ x : ℕ in atTop,
      ((K * x : ℕ) : ℝ) * Real.exp (- L x / Real.log (z x : ℝ) +
          2 * Real.exp 1 * (20 * Real.log (Real.log (z x : ℝ)) + 40)) ≤
        ((K * x : ℕ) : ℝ) / L x := by
    filter_upwards [h1, h3, h4, hLL_top.eventually_ge_atTop 10, hL_top.eventually_ge_atTop 10] with
      x hx1 hx3 hx4 hLL hL
    have hz_ge : 3 ≤ z x := by omega
    have hlogz_pos : 0 < Real.log (z x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z x))
    have h1' : - L x / Real.log (z x : ℝ) ≤ - 200 * LL x := by
      have hdiv : 200 * LL x ≤ L x / Real.log (z x : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        have := (le_div_iff₀ (by linarith : 0 < 200 * LL x)).mp hx4.2.2
        linarith
      rw [neg_div]; linarith
    have hlogz_le_L : Real.log (z x : ℝ) ≤ L x :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < z x)) (by exact_mod_cast hx4.2.1.le)
    have hloglogz_le : Real.log (Real.log (z x : ℝ)) ≤ LL x :=
      Real.log_le_log hlogz_pos hlogz_le_L
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hterm2 : 2 * Real.exp 1 * (20 * Real.log (Real.log (z x : ℝ)) + 40) ≤ 120 * LL x + 240 := by
      have hnonneg : 0 ≤ 20 * Real.log (Real.log (z x : ℝ)) + 40 := by
        have hz3 : Real.exp 1 ≤ (z x : ℝ) := by
          have : (3 : ℝ) ≤ (z x : ℝ) := by exact_mod_cast hz_ge
          linarith
        have hlogz1 : 1 ≤ Real.log (z x : ℝ) := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (z x : ℝ) := Real.log_le_log (Real.exp_pos 1) hz3
        have : 0 ≤ Real.log (Real.log (z x : ℝ)) := Real.log_nonneg hlogz1
        linarith
      nlinarith
    have hexp_le : - L x / Real.log (z x : ℝ) +
        2 * Real.exp 1 * (20 * Real.log (Real.log (z x : ℝ)) + 40) ≤ - LL x := by
      linarith
    calc
      ((K * x : ℕ) : ℝ) * Real.exp (- L x / Real.log (z x : ℝ) +
          2 * Real.exp 1 * (20 * Real.log (Real.log (z x : ℝ)) + 40))
          ≤ ((K * x : ℕ) : ℝ) * Real.exp (- LL x) := by
            gcongr
      _ = ((K * x : ℕ) : ℝ) / L x := by
            rw [Real.exp_neg, Real.exp_log (by linarith), div_eq_mul_inv]
  have h8 : ∀ᶠ x : ℕ in atTop,
      (7 * ((K * x : ℕ) : ℝ) / L x) *
          Real.exp (- ((Real.log (Real.log ((z x : ℝ) + 1)) - 2) -
            (20 * Real.log (Real.log (y x : ℝ)) + 40) - 1) / 4) < T x := by
    have hsmall : ∀ᶠ x : ℕ in atTop, LLL x / LL x < 1 / 50 :=
      hLLL_div_LL.eventually (gt_mem_nhds (by norm_num))
    let C_need : ℝ := 4 * Real.log (2100 * (K : ℝ) + 1) + 200
    filter_upwards [h1, h3, h4, hLL_top.eventually_ge_atTop (4 * C_need + 100),
      hL_top.eventually_ge_atTop 10, hsmall] with x hx1 hx3 hx4 hLL hL hsm
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hL_pos : 0 < L x := by linarith
    have hLL_pos : 0 < LL x := by
      have : 0 ≤ C_need := by
        dsimp [C_need]
        have : 0 ≤ Real.log (2100 * (K : ℝ) + 1) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 2100 * (K : ℝ) by positivity])
        linarith
      linarith
    have hLLL_lt : 21 * LLL x < LL x / 2 + 1 := by
      have := (div_lt_iff₀ hLL_pos).mp hsm; linarith
    have hlogz1_ge : L x / (200 * LL x) ≤ Real.log ((z x : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (Real.exp (L x / (200 * LL x)))
      calc L x / (200 * LL x) = Real.log (Real.exp (L x / (200 * LL x))) := (Real.log_exp _).symm
        _ ≤ Real.log ((z x : ℝ) + 1) := Real.log_le_log (Real.exp_pos _) hlt.le
    have hloglogz1_ge : LL x - Real.log 200 - LLL x ≤ Real.log (Real.log ((z x : ℝ) + 1)) := by
      calc LL x - Real.log 200 - LLL x
          = Real.log (L x / (200 * LL x)) := by
            rw [Real.log_div hL_pos.ne' (by positivity), Real.log_mul (by norm_num) hLL_pos.ne']
            ring
        _ ≤ Real.log (Real.log ((z x : ℝ) + 1)) :=
            Real.log_le_log (by positivity) hlogz1_ge
    have hlogy_le : Real.log (y x : ℝ) ≤ 2 * LL x := by
      have hy_pos : (0 : ℝ) < (y x : ℝ) := by exact_mod_cast (show 0 < y x by omega)
      calc Real.log (y x : ℝ) ≤ Real.log ((L x) ^ 2) :=
            Real.log_le_log hy_pos (Nat.floor_le (by positivity))
        _ = 2 * LL x := by rw [Real.log_pow]; ring
    have hloglogy_le : Real.log (Real.log (y x : ℝ)) ≤ Real.log 2 + LLL x := by
      have hy6 : (6 : ℝ) ≤ (y x : ℝ) := by exact_mod_cast hx3.2.1
      have hlogy_pos : 0 < Real.log (y x : ℝ) := Real.log_pos (by linarith)
      calc Real.log (Real.log (y x : ℝ)) ≤ Real.log (2 * LL x) := Real.log_le_log hlogy_pos hlogy_le
        _ = Real.log 2 + LLL x := Real.log_mul (by norm_num) hLL_pos.ne'
    have hlog200 : Real.log 200 ≤ 6 := by
      have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := by gcongr
      norm_num at hpow
      calc Real.log 200 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) (by linarith)
        _ = 6 := Real.log_exp 6
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hC_ge : 200 ≤ C_need := by
      dsimp [C_need]
      have : 0 ≤ Real.log (2100 * (K : ℝ) + 1) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 2100 * (K : ℝ) by positivity])
      linarith
    have hdiff_ge : C_need ≤ (Real.log (Real.log ((z x : ℝ) + 1)) - 2) -
        (20 * Real.log (Real.log (y x : ℝ)) + 40) - 1 := by
      linarith
    have hexp_lt : Real.exp (- ((Real.log (Real.log ((z x : ℝ) + 1)) - 2) -
        (20 * Real.log (Real.log (y x : ℝ)) + 40) - 1) / 4) < 1 / (2100 * (K : ℝ) + 1) := by
      have hle : - ((Real.log (Real.log ((z x : ℝ) + 1)) - 2) -
          (20 * Real.log (Real.log (y x : ℝ)) + 40) - 1) / 4 < - Real.log (2100 * (K : ℝ) + 1) := by
        dsimp [C_need] at hdiff_ge; linarith
      calc Real.exp _ < Real.exp (- Real.log (2100 * (K : ℝ) + 1)) := Real.exp_lt_exp.mpr hle
        _ = 1 / (2100 * (K : ℝ) + 1) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hcoef_pos : 0 < 7 * ((K * x : ℕ) : ℝ) / L x := by
      push_cast; positivity
    calc
      (7 * ((K * x : ℕ) : ℝ) / L x) *
          Real.exp (- ((Real.log (Real.log ((z x : ℝ) + 1)) - 2) -
            (20 * Real.log (Real.log (y x : ℝ)) + 40) - 1) / 4)
          < (7 * ((K * x : ℕ) : ℝ) / L x) * (1 / (2100 * (K : ℝ) + 1)) := by gcongr
      _ ≤ T x := by
          dsimp [T]; push_cast
          have hden1 : 0 < L x * (2100 * (K : ℝ) + 1) := by positivity
          have hden2 : 0 < 300 * L x := by positivity
          rw [mul_one_div, div_div, div_le_div_iff₀ hden1 hden2]
          nlinarith
  obtain ⟨x, hx⟩ := (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and h8))))))).exists
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8⟩
  exact ⟨x, hx1, hx3.1, hx3.2.1, hx4.1, hx4.2.1, hx2, hx5, hx6, hx7, hx8⟩

lemma disproof_aux : ¬ (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (h n : ℝ) ≤ C * Real.log (n : ℝ)) := by
  classical
  rintro ⟨C, hC⟩
  let K : ℕ := max 10 (Nat.ceil (4 * max C 1) + 1)
  have hK10 : 10 ≤ K := le_max_left _ _
  have hKC : 3 * C < (K : ℝ) := by
    have h1 : (Nat.ceil (4 * max C 1) + 1 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 10 (Nat.ceil (4 * max C 1) + 1)
    have h2 : 4 * max C 1 ≤ (Nat.ceil (4 * max C 1) : ℝ) := Nat.le_ceil _
    have h3 : C ≤ max C 1 := le_max_left _ _
    have h4 : 1 ≤ max C 1 := le_max_right _ _
    linarith
  obtain ⟨x, hx16, hKy, h6y, hyz, hzx, hK_le, hz_T, hbad_sum, hrankin_num, hshrink_num⟩ :=
    eventually_disproof_params K hK10
  set y := Nat.floor ((Real.log (x : ℝ)) ^ 2)
  set z := Nat.floor (Real.exp (Real.log (x : ℝ) / (200 * Real.log (Real.log (x : ℝ)))))
  set T := (x : ℝ) / (300 * Real.log (x : ℝ))
  set m := K * x
  let P_all := (Icc 1 x).filter Nat.Prime
  let P_med := (Ioc y z).filter Nat.Prime
  let P_zero := P_all \ P_med
  let U_0 := (Icc 1 m).filter (fun i => ∀ p ∈ P_zero, ¬ (p ∣ i))
  -- Split U_0 into U_01 (has prime factor > x) and U_02 (all prime factors in (y, z])
  let U_01 := U_0.filter (fun i => ∃ q, q.Prime ∧ x < q ∧ q ∣ i)
  let U_02 := U_0.filter (fun i => ∀ q, q.Prime → q ∣ i → q ≤ x)
  have hU0_sub_union : U_0 ⊆ U_01 ∪ U_02 := by
    intro i hi
    by_cases hq : ∃ q, q.Prime ∧ x < q ∧ q ∣ i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi, hq⟩)
    · push Not at hq
      exact mem_union_right _ (mem_filter.mpr ⟨hi, fun q hqp hqd => not_lt.mp (fun hlt => hq q hqp hlt hqd)⟩)
  -- Bound |U_01| <= 6 * m / log x
  have hU01_sub : U_01 ⊆ (Icc 1 m).filter Nat.Prime := by
    intro i hi
    simp only [U_01, U_0, mem_filter] at hi
    rcases hi.2 with ⟨q, hqp, hqx, hqdvd⟩
    rcases hqdvd with ⟨d, rfl⟩
    have hi1 : 1 ≤ q * d := (mem_Icc.mp hi.1.1).1
    have him : q * d ≤ K * x := (mem_Icc.mp hi.1.1).2
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd_eq0 : d = 0 := by omega
      rw [hd_eq0, mul_zero] at hi1
      omega
    have hd_lt_K : d < K := by nlinarith
    have hd_eq1 : d = 1 := by
      by_contra hd1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hp_le_d : p ≤ d := Nat.le_of_dvd (by omega) hpd
      have hp_le_y : p ≤ y := by omega
      have hp_zero : p ∈ P_zero := by
        simp only [P_zero, P_all, P_med, Finset.mem_sdiff, mem_filter, mem_Icc, mem_Ioc]
        exact ⟨⟨⟨hp.one_lt.le, by omega⟩, hp⟩, fun h => by omega⟩
      exact hi.1.2 p hp_zero (dvd_mul_of_dvd_right hpd q)
    subst hd_eq1
    rw [mul_one] at hi ⊢
    exact mem_filter.mpr ⟨hi.1.1, hqp⟩
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hU01_card : (U_01.card : ℝ) ≤ 6 * (m : ℝ) / Real.log (x : ℝ) := by
    have hm2 : 2 ≤ m := by dsimp [m]; nlinarith
    have hlog_le : Real.log (x : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast (show x ≤ K * x by nlinarith))
    calc
      (U_01.card : ℝ) ≤ (((Icc 1 m).filter Nat.Prime).card : ℝ) := by exact_mod_cast card_le_card hU01_sub
      _ ≤ 6 * (m : ℝ) / Real.log (m : ℝ) := card_primes_Icc_le m hm2
      _ ≤ 6 * (m : ℝ) / Real.log (x : ℝ) := by gcongr
  -- Bound |U_02| <= m / log x using Rankin's trick
  have hU02_sub : U_02 ⊆ (Icc 1 m).filter (fun i => ∀ p, p.Prime → p ∣ i → p ∈ P_med) := by
    intro i hi
    simp only [U_02, U_0, mem_filter] at hi ⊢
    refine ⟨hi.1.1, fun p hp hpi => ?_⟩
    have hpx : p ≤ x := hi.2 p hp hpi
    have hp_all : p ∈ P_all := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, hpx⟩, hp⟩
    by_contra hp_nmed
    have hp_zero : p ∈ P_zero := Finset.mem_sdiff.mpr ⟨hp_all, hp_nmed⟩
    exact hi.1.2 p hp_zero hpi
  have hU02_card : (U_02.card : ℝ) ≤ (m : ℝ) / Real.log (x : ℝ) := by
    have hz3 : 3 ≤ z := by omega
    have hlogz_ge1 : (1 : ℝ) ≤ Real.log (z : ℝ) := by
      have : Real.exp 1 ≤ (z : ℝ) := by
        have : (7 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 7 ≤ z by omega)
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 1) this
    have hlogz_gt1 : (1 : ℝ) < Real.log (z : ℝ) := by
      have : Real.exp 1 < (z : ℝ) := by
        have : (7 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 7 ≤ z by omega)
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (z : ℝ) := Real.log_lt_log (Real.exp_pos 1) this
    let σ : ℝ := 1 - 1 / Real.log (z : ℝ)
    have hσ_pos : 0 < σ := by
      dsimp [σ]
      have : 1 / Real.log (z : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hlogz_gt1
      linarith
    have h1 : (U_02.card : ℝ) ≤ ((m : ℝ) ^ σ) *
        ∑ i ∈ (Icc 1 m).filter (fun i => ∀ p, p.Prime → p ∣ i → p ∈ P_med), (i : ℝ) ^ (-σ) := by
      have hterm : ∀ i ∈ U_02, (1 : ℝ) ≤ (m : ℝ) ^ σ * (i : ℝ) ^ (-σ) := by
        intro i hi
        have hi_Icc := (mem_filter.mp (mem_filter.mp hi).1).1
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (mem_Icc.mp hi_Icc).1
        have hi_le : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hi_Icc).2
        have hpow : (i : ℝ) ^ σ ≤ (m : ℝ) ^ σ := Real.rpow_le_rpow hi_pos.le hi_le hσ_pos.le
        rw [Real.rpow_neg hi_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hi_pos σ)]
        exact hpow
      calc
        (U_02.card : ℝ) = ∑ _i ∈ U_02, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ U_02, ((m : ℝ) ^ σ * (i : ℝ) ^ (-σ)) := sum_le_sum hterm
        _ = (m : ℝ) ^ σ * ∑ i ∈ U_02, (i : ℝ) ^ (-σ) := by rw [← mul_sum]
        _ ≤ (m : ℝ) ^ σ * ∑ i ∈ (Icc 1 m).filter (fun i => ∀ p, p.Prime → p ∣ i → p ∈ P_med),
              (i : ℝ) ^ (-σ) := by gcongr
    have heuler := sum_smooth_rpow_le_prod P_med (fun p hp => (mem_filter.mp hp).2) m hσ_pos
    have hprod_le : ∏ p ∈ P_med, (1 / (1 - (p : ℝ) ^ (-σ))) ≤
        Real.exp (2 * Real.exp 1 * (20 * Real.log (Real.log (z : ℝ)) + 40)) := by
      have hterm : ∀ p ∈ P_med, 1 / (1 - (p : ℝ) ^ (-σ)) ≤ Real.exp (2 * Real.exp 1 / (p : ℝ)) := by
        intro p hp
        simp only [P_med, mem_filter, mem_Ioc] at hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
        have hp_gt6 : (6 : ℝ) < (p : ℝ) := by exact_mod_cast (show 6 < p by omega)
        have hp_le_z : (p : ℝ) ≤ (z : ℝ) := by exact_mod_cast hp.1.2
        have hp_rpow : (p : ℝ) ^ (-σ) ≤ Real.exp 1 / (p : ℝ) := by
          have h1' : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (1 / Real.log (z : ℝ)) / (p : ℝ) := by
            dsimp [σ]
            rw [show -(1 - 1 / Real.log (z : ℝ)) = 1 / Real.log (z : ℝ) - 1 by ring,
              Real.rpow_sub hp_pos, Real.rpow_one]
          rw [h1']
          gcongr
          calc (p : ℝ) ^ (1 / Real.log (z : ℝ))
              ≤ (z : ℝ) ^ (1 / Real.log (z : ℝ)) :=
                Real.rpow_le_rpow hp_pos.le hp_le_z (by positivity)
            _ = Real.exp 1 := by
                rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < z by omega))]
                rw [mul_one_div_cancel (by linarith)]
        have hp_half : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
          have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have : Real.exp 1 / (p : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
          linarith
        have hinv : 1 / (1 - (p : ℝ) ^ (-σ)) ≤ 1 + 2 * (p : ℝ) ^ (-σ) := by
          have hnn : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have hexp : 1 + 2 * (p : ℝ) ^ (-σ) ≤ Real.exp (2 * (p : ℝ) ^ (-σ)) := by
          linarith [Real.add_one_le_exp (2 * (p : ℝ) ^ (-σ))]
        have hexp2 : Real.exp (2 * (p : ℝ) ^ (-σ)) ≤ Real.exp (2 * Real.exp 1 / (p : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc]
          gcongr
        linarith
      calc
        ∏ p ∈ P_med, (1 / (1 - (p : ℝ) ^ (-σ)))
            ≤ ∏ p ∈ P_med, Real.exp (2 * Real.exp 1 / (p : ℝ)) :=
              prod_le_prod (fun p hp => by
                have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
                have : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
                positivity) hterm
        _ = Real.exp (∑ p ∈ P_med, 2 * Real.exp 1 / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ = Real.exp (2 * Real.exp 1 * ∑ p ∈ P_med, (1 : ℝ) / (p : ℝ)) := by
              congr 1; rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
        _ ≤ Real.exp (2 * Real.exp 1 * (20 * Real.log (Real.log (z : ℝ)) + 40)) := by
              apply Real.exp_le_exp.mpr
              gcongr
              have hsub : P_med ⊆ (Icc 1 z).filter Nat.Prime := by
                intro p hp
                simp only [P_med, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
                exact ⟨⟨hp.2.one_lt.le, hp.1.2⟩, hp.2⟩
              exact le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
                (sum_inv_prime_le hz3)
    have hm_rpow : (m : ℝ) ^ σ ≤ (m : ℝ) * Real.exp (- Real.log (x : ℝ) / Real.log (z : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; exact_mod_cast (by nlinarith : 0 < K * x)
      rw [show (m : ℝ) ^ σ = (m : ℝ) * Real.exp (- Real.log (m : ℝ) / Real.log (z : ℝ)) by
        dsimp [σ]
        rw [Real.rpow_def_of_pos hm_pos]
        have heq : Real.log (m : ℝ) * (1 - 1 / Real.log (z : ℝ)) =
            Real.log (m : ℝ) + (- Real.log (m : ℝ) / Real.log (z : ℝ)) := by ring
        rw [heq, Real.exp_add, Real.exp_log hm_pos]]
      gcongr
      dsimp [m]; nlinarith
    calc
      (U_02.card : ℝ) ≤ (m : ℝ) ^ σ * ∏ p ∈ P_med, (1 / (1 - (p : ℝ) ^ (-σ))) :=
        le_trans h1 (mul_le_mul_of_nonneg_left heuler (by positivity))
      _ ≤ ((m : ℝ) * Real.exp (- Real.log (x : ℝ) / Real.log (z : ℝ))) *
            Real.exp (2 * Real.exp 1 * (20 * Real.log (Real.log (z : ℝ)) + 40)) := by
            refine mul_le_mul hm_rpow hprod_le (prod_nonneg fun p hp => ?_) (by positivity)
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
            have : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
            positivity
      _ = (m : ℝ) * Real.exp (- Real.log (x : ℝ) / Real.log (z : ℝ) +
            2 * Real.exp 1 * (20 * Real.log (Real.log (z : ℝ)) + 40)) := by
            rw [mul_assoc, ← Real.exp_add]
      _ ≤ (m : ℝ) / Real.log (x : ℝ) := hrankin_num
  have hU0_card : (U_0.card : ℝ) ≤ 7 * (m : ℝ) / Real.log (x : ℝ) := by
    have hle : U_0.card ≤ U_01.card + U_02.card :=
      le_trans (card_le_card hU0_sub_union) (card_union_le _ _)
    have hler : (U_0.card : ℝ) ≤ (U_01.card : ℝ) + (U_02.card : ℝ) := by exact_mod_cast hle
    have hadd : 6 * (m : ℝ) / Real.log (x : ℝ) + (m : ℝ) / Real.log (x : ℝ) =
        7 * (m : ℝ) / Real.log (x : ℝ) := by ring
    linarith only [hler, hU01_card, hU02_card, hadd]
  -- Step 2: Greedy cover on P_med
  have hP_med_info : ∀ p ∈ P_med, p.Prime ∧ p ≠ 2 ∧ y < p ∧ p ≤ z := by
    intro p hp
    simp only [P_med, mem_filter, mem_Ioc] at hp
    exact ⟨hp.2, by omega, hp.1.1, hp.1.2⟩
  have hsum_Pmed_ge : (Real.log (Real.log ((z : ℝ) + 1)) - 2) -
      (20 * Real.log (Real.log (y : ℝ)) + 40) ≤ ∑ p ∈ P_med, (1 : ℝ) / (p : ℝ) := by
    have hdisj : Disjoint ((Icc 1 y).filter Nat.Prime) P_med := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_Icc.mp (mem_filter.mp hp1).1).2
      have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
      omega
    have hunion : (Icc 1 y).filter Nat.Prime ∪ P_med = (Icc 1 z).filter Nat.Prime := by
      ext p
      simp only [P_med, mem_union, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpy : p ≤ y
        · exact Or.inl ⟨⟨h1, hpy⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    have hsum_eq : ∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ P_med, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ (Icc 1 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      rw [← sum_union hdisj, hunion]
    have hge := sum_inv_prime_ge (show 2 ≤ z by omega)
    have hle := sum_inv_prime_le (show 3 ≤ y by omega)
    linarith
  have hshrink : (U_0.card : ℝ) * Real.exp (- ((∑ p ∈ P_med, (1 : ℝ) / (p : ℝ)) - 1) / 4) < T := by
    have hexp : Real.exp (- ((∑ p ∈ P_med, (1 : ℝ) / (p : ℝ)) - 1) / 4) ≤
        Real.exp (- ((Real.log (Real.log ((z : ℝ) + 1)) - 2) -
          (20 * Real.log (Real.log (y : ℝ)) + 40) - 1) / 4) := by
      apply Real.exp_le_exp.mpr; linarith
    calc
      (U_0.card : ℝ) * Real.exp (- ((∑ p ∈ P_med, (1 : ℝ) / (p : ℝ)) - 1) / 4)
          ≤ (7 * (m : ℝ) / Real.log (x : ℝ)) *
              Real.exp (- ((Real.log (Real.log ((z : ℝ) + 1)) - 2) -
                (20 * Real.log (Real.log (y : ℝ)) + 40) - 1) / 4) := by gcongr
      _ < T := hshrink_num
  obtain ⟨r_med, hr_med⟩ := greedy_cover hP_med_info (filter_subset _ _) (by omega)
    (by dsimp [T]; positivity) hz_T hbad_sum hshrink
  -- Step 3: Cover remaining uncovered elements with fresh primes > x
  set U_rem := U_0.filter (fun u => ∀ p ∈ P_med, ¬ (p ∣ (r_med p) ^ 2 + u))
  have hUrem_sub : ∀ u ∈ U_rem, 1 ≤ u ∧ u ≤ K * x := fun u hu =>
    mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1
  obtain ⟨P_extra, r_extra, hPe, hPe_card, hPe_cov⟩ :=
    cover_remaining_set U_rem hx16 hK_le hUrem_sub hr_med.le
  -- Assemble P_final = P_all ∪ P_extra and r_final
  let P_final := P_all ∪ P_extra
  let r_final : ℕ → ℕ := fun p =>
    if p ∈ P_med then r_med p
    else if p ∈ P_extra then r_extra p
    else 0
  have hP_final_prime : ∀ p ∈ P_final, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with h1 | h2
    · exact (mem_filter.mp h1).2
    · exact (hPe p h2).1
  have h2_in_P : 2 ∈ P_final :=
    mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by norm_num, by omega⟩, Nat.prime_two⟩)
  have hcover : ∀ i ∈ Icc 1 m, ∃ p ∈ P_final, p ∣ (r_final p) ^ 2 + i := by
    intro i hi
    by_cases h0 : ∃ p ∈ P_zero, p ∣ i
    · obtain ⟨p, hp0, hpi⟩ := h0
      have hp_all : p ∈ P_all := (Finset.mem_sdiff.mp hp0).1
      have hp_nmed : p ∉ P_med := (Finset.mem_sdiff.mp hp0).2
      have hp_nex : p ∉ P_extra := by
        intro hpe
        have h1 : p ≤ x := (mem_Icc.mp (mem_filter.mp hp_all).1).2
        have h2 : x < p := (hPe p hpe).2.1
        omega
      refine ⟨p, mem_union_left _ hp_all, ?_⟩
      simpa [r_final, hp_nmed, hp_nex] using hpi
    · push Not at h0
      have hiU0 : i ∈ U_0 := mem_filter.mpr ⟨hi, h0⟩
      by_cases hmed : ∃ p ∈ P_med, p ∣ (r_med p) ^ 2 + i
      · obtain ⟨p, hpmed, hpi⟩ := hmed
        have hp_all : p ∈ P_all := by
          simp only [P_med, P_all, mem_filter, mem_Ioc, mem_Icc] at hpmed ⊢
          exact ⟨⟨hpmed.2.one_lt.le, by omega⟩, hpmed.2⟩
        refine ⟨p, mem_union_left _ hp_all, ?_⟩
        simpa [r_final, hpmed] using hpi
      · push Not at hmed
        have hiUrem : i ∈ U_rem := mem_filter.mpr ⟨hiU0, hmed⟩
        obtain ⟨p, hpex, hpi⟩ := hPe_cov i hiUrem
        have hp_nmed : p ∉ P_med := by
          intro hpm
          have h1 : p ≤ z := (mem_Ioc.mp (mem_filter.mp hpm).1).2
          have h2 : x < p := (hPe p hpex).2.1
          omega
        refine ⟨p, mem_union_right _ hpex, ?_⟩
        simpa [r_final, hp_nmed, hpex] using hpi
  set n := ∏ p ∈ P_final, p
  have hm_lt_hn : m < h n := lt_h_of_prime_cover hP_final_prime ⟨2, h2_in_P⟩ r_final hcover
  have hn2 : 2 ≤ n := Nat.le_of_dvd (prod_pos fun p hp => (hP_final_prime p hp).pos)
    (dvd_prod_of_mem _ h2_in_P)
  have hlog_n : Real.log (n : ℝ) ≤ 3 * (x : ℝ) := by
    have hdisj : Disjoint P_all P_extra := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p ≤ x := (mem_Icc.mp (mem_filter.mp hp1).1).2
      have h2 : x < p := (hPe p hp2).2.1
      omega
    have hlog_eq : Real.log (n : ℝ) = ∑ p ∈ P_all, Real.log (p : ℝ) +
        ∑ p ∈ P_extra, Real.log (p : ℝ) := by
      dsimp [n, P_final]
      have hPall_ne : ((∏ p ∈ P_all, p : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (prod_pos fun p hp => (mem_filter.mp (show p ∈ (Icc 1 x).filter Nat.Prime from hp)).2.pos).ne'
      have hPex_ne : ((∏ p ∈ P_extra, p : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (prod_pos fun p hp => (hPe p hp).1.pos).ne'
      rw [prod_union hdisj, Nat.cast_mul, Real.log_mul hPall_ne hPex_ne]
      congr 1
      · rw [Nat.cast_prod, Real.log_prod fun p hp => by
          exact_mod_cast (mem_filter.mp (show p ∈ (Icc 1 x).filter Nat.Prime from hp)).2.ne_zero]
      · rw [Nat.cast_prod, Real.log_prod fun p hp => by exact_mod_cast (hPe p hp).1.ne_zero]
    rw [hlog_eq]
    have hsum1 : ∑ p ∈ P_all, Real.log (p : ℝ) ≤ 2 * (x : ℝ) := by
      have hsub : P_all ⊆ (range (x + 1)).filter Nat.Prime := by
        intro p hp
        simp only [P_all, mem_filter, mem_Icc, mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      exact le_trans (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)) (sum_log_primes_le x)
    have hsum2 : ∑ p ∈ P_extra, Real.log (p : ℝ) ≤ (x : ℝ) := by
      have hterm : ∀ p ∈ P_extra, Real.log (p : ℝ) ≤ 210 * Real.log (x : ℝ) := by
        intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hPe p hp).1.pos
        calc Real.log (p : ℝ) ≤ Real.log (((x ^ 210 : ℕ) : ℝ)) :=
              Real.log_le_log hp_pos (by exact_mod_cast (hPe p hp).2.2)
          _ = 210 * Real.log (x : ℝ) := by push_cast; rw [Real.log_pow]; norm_num
      calc
        ∑ p ∈ P_extra, Real.log (p : ℝ)
            ≤ ∑ _p ∈ P_extra, (210 * Real.log (x : ℝ)) := sum_le_sum hterm
        _ = (P_extra.card : ℝ) * (210 * Real.log (x : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ T * (210 * Real.log (x : ℝ)) := by
              gcongr; exact le_trans (by exact_mod_cast hPe_card) hr_med.le
        _ = (7 / 10 : ℝ) * (x : ℝ) := by dsimp [T]; field_simp; ring
        _ ≤ (x : ℝ) := by linarith [show (0 : ℝ) ≤ (x : ℝ) by positivity]
    linarith
  have hC_bound := hC n hn2
  have hm_lt_hn_r : (m : ℝ) < (h n : ℝ) := by exact_mod_cast hm_lt_hn
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hm_eq : (m : ℝ) = (K : ℝ) * (x : ℝ) := by dsimp [m]; push_cast; rfl
  by_cases hC0 : C ≤ 0
  · have hle0 : C * Real.log (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hlog_n_nn
    have hm_pos : (0 : ℝ) < (m : ℝ) := by rw [hm_eq]; positivity
    linarith only [hC_bound, hm_lt_hn_r, hle0, hm_pos]
  · push Not at hC0
    have h1 : C * Real.log (n : ℝ) ≤ 3 * C * (x : ℝ) := by nlinarith only [hC0, hlog_n]
    have h2 : 3 * C * (x : ℝ) < (K : ℝ) * (x : ℝ) := by nlinarith only [hKC, hx_pos]
    linarith only [hC_bound, hm_lt_hn_r, hm_eq, h1, h2]

end OMA.P_mo_70307_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70307_c2.main) :=
  OMA.P_mo_70307_c2.disproof_aux

