import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R2
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of `TwinPrimes.twin_primes.R3.H2.R3.H4.R2.H2`.

Bounds the prime and squarefree-semiprime reciprocal sums `W 1 + W 2 ≤ 0.7834` for all
sufficiently large `x`:
1. Proves Mertens' first theorem `log N - 9 ≤ ∑_{p ≤ N} (log p) / p ≤ log N + 2` from
   Legendre's formula, Stirling's lower bound, and Chebyshev's `θ(N) ≤ 2 N log 2`.
2. Deduces a 1D summation-by-parts bound for any nonnegative antitone function `φ` on `[a, b]`
   against the normalized prime measure `μ_x(p) = (log p) / (L * p)`.
3. Identifies the exact algebraic kernels `H(p) / p = (1 - α_p) * μ_x(p)` and
   `H(p * q) / (p * q) = Φ(α_p, α_q) * μ_x(p) * μ_x(q)` where `Φ` is nonnegative, bounded by `2`,
   and antitone in both arguments.
4. Evaluates `G(α) = ∫_α^(1-α) Φ(α, β) dβ` explicitly via the Fundamental Theorem of Calculus
   and bounds `1/2 + ∫_0^(1/2) G(α) dα ≤ 373/1280 + (17/24) log 2 < 0.7830 < 0.7834`, with all
   `O_v(1 / L)` remainder terms vanishing as `x → ∞`.
-/

open Finset Filter ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

/- ### Section 1: Elementary Log Bounds and Mertens' First Theorem -/

private lemma log_two_lt : Real.log 2 < (694 : ℝ) / 1000 := by
  have h1 : (2 : ℝ) < Real.exp ((694 : ℝ) / 1000) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (694 : ℝ) / 1000) 6
    have hnum : (2 : ℝ) < ∑ i ∈ range 6, ((694 : ℝ) / 1000) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have h2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h1
  rwa [Real.log_exp] at h2

private lemma log_factorial_lower {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log ((N.factorial : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hterm : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp (N : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg N) (N + 1)
    have hmem : N ∈ range (N + 1) := mem_range.mpr (Nat.lt_succ_self N)
    have hle : (N : ℝ) ^ N / (N.factorial : ℝ) ≤
        ∑ i ∈ range (N + 1), (N : ℝ) ^ i / (Nat.factorial i : ℝ) :=
      single_le_sum (f := fun i => (N : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) hmem
    exact hle.trans hs
  have hlog := Real.log_le_log (by positivity) hterm
  rw [Real.log_div (by positivity) hfpos.ne', Real.log_pow, Real.log_exp] at hlog
  linarith

private lemma log_factorial_upper {N : ℕ} :
    Real.log ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  have hfac : N.factorial ≤ N ^ N := by
    have hprod : N.factorial = ∏ i ∈ Icc 1 N, i := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]
    rw [hprod]
    calc
      ∏ i ∈ Icc 1 N, i ≤ ∏ _i ∈ Icc 1 N, N := Finset.prod_le_prod' fun i hi => (mem_Icc.mp hi).2
      _ = N ^ N := by simp
  have hfpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hle : ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast hfac
  have hlog := Real.log_le_log hfpos hle
  rwa [Real.log_pow] at hlog

private noncomputable def thetaN (N : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)

private lemma choose_odd_le_pow (m : ℕ) :
    (2 * m + 1).choose (m + 1) ≤ 2 ^ (2 * m) := by
  have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    have := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
  have hsum := Nat.sum_range_choose (2 * m + 1)
  have hm1 : m ∈ range (2 * m + 2) := mem_range.mpr (by omega)
  have hm2 : m + 1 ∈ range (2 * m + 2) := mem_range.mpr (by omega)
  have hpair : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
      ∑ i ∈ range (2 * m + 2), (2 * m + 1).choose i := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 2) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.sum_le_sum_of_subset hsub (f := fun i => (2 * m + 1).choose i)
    rwa [Finset.sum_pair (by omega : m ≠ m + 1)] at this
  rw [hsum, hsym] at hpair
  have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
  omega

private lemma thetaN_step (m : ℕ) (hm : 1 ≤ m) :
    thetaN (2 * m + 1) - thetaN (m + 1) ≤ (2 * (m : ℝ)) * Real.log 2 := by
  set S := (Ioc (m + 1) (2 * m + 1)).filter Nat.Prime
  have hsub : (Icc 1 (m + 1)).filter Nat.Prime ⊆ (Icc 1 (2 * m + 1)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hsdiff : ((Icc 1 (2 * m + 1)).filter Nat.Prime) \ ((Icc 1 (m + 1)).filter Nat.Prime) = S := by
    ext p
    simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, hp⟩, hnot⟩
      refine ⟨⟨?_, h2⟩, hp⟩
      by_contra hle
      exact hnot ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨⟨by omega, h2⟩, hp⟩, fun h => by omega⟩
  have hdiff : thetaN (2 * m + 1) - thetaN (m + 1) = ∑ p ∈ S, Real.log (p : ℝ) := by
    unfold thetaN
    rw [← Finset.sum_sdiff hsub, hsdiff]
    ring
  rw [hdiff]
  have hdvd : (∏ p ∈ S, p) ∣ (2 * m + 1).choose (m + 1) := by
    refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
    intro p hp
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
    have hdiv := hpr.dvd_choose_add (a := m + 1) (b := m) (by omega) (by omega) (by omega)
    simpa [show m + 1 + m = 2 * m + 1 by omega] using hdiv
  have hpos_ch : 0 < (2 * m + 1).choose (m + 1) := Nat.choose_pos (by omega)
  have hprod_le : (∏ p ∈ S, p) ≤ 2 ^ (2 * m) :=
    (Nat.le_of_dvd hpos_ch hdvd).trans (choose_odd_le_pow m)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => by
      dsimp only [S] at hp
      exact (Finset.mem_filter.mp hp).2.pos
  have hlog_prod : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlog_prod]
  have hleR : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hprod_le
  have hlog := Real.log_le_log hprod_pos hleR
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  exact hlog

private lemma thetaN_le (N : ℕ) : thetaN N ≤ 2 * (N : ℝ) * Real.log 2 := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n ≤ 1
    · have hemp : (Icc 1 n).filter Nat.Prime = ∅ := by
        ext p
        simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
        rintro ⟨⟨_, h2⟩, hp⟩
        have := hp.two_le
        omega
      unfold thetaN
      rw [hemp, sum_empty]
      positivity
    · by_cases h2 : n = 2
      · subst h2
        have hs : (Icc 1 2).filter Nat.Prime = {2} := by
          ext p
          simp only [mem_filter, mem_Icc, mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩; have := hp.two_le; omega
          · rintro rfl; exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        unfold thetaN
        rw [hs, sum_singleton]
        norm_num
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm2 : 2 ≤ m := by omega
          have hcomp : ¬ n.Prime := by
            intro hp
            have h2d : 2 ∣ n := ⟨m, by omega⟩
            rcases hp.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
          have heq : (Icc 1 n).filter Nat.Prime = (Icc 1 (n - 1)).filter Nat.Prime := by
            ext p
            simp only [mem_filter, mem_Icc]
            constructor
            · rintro ⟨⟨ha, hb⟩, hp⟩
              refine ⟨⟨ha, ?_⟩, hp⟩
              by_contra hlt
              have heq' : p = n := by omega
              exact hcomp (heq' ▸ hp)
            · rintro ⟨⟨ha, hb⟩, hp⟩
              exact ⟨⟨ha, by omega⟩, hp⟩
          have hth : thetaN n = thetaN (n - 1) := by unfold thetaN; rw [heq]
          rw [hth]
          have hih := ih (n - 1) (by omega)
          have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
        · have hm1 : 1 ≤ m := by omega
          have hih := ih (m + 1) (by omega)
          have hst := thetaN_step m hm1
          rw [hm]
          have hcast : ((2 * m + 1 : ℕ) : ℝ) = (m + 1 : ℕ) + (m : ℝ) := by push_cast; ring
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          linarith [show 2 * ((2 * m + 1 : ℕ) : ℝ) * Real.log 2 =
            2 * ((m + 1 : ℕ) : ℝ) * Real.log 2 + 2 * (m : ℝ) * Real.log 2 by push_cast; ring]

private lemma sum_log_div_mul_pred_le (N : ℕ) :
    (∑ k ∈ Icc 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 8 := by
  have hterm : ∀ k ∈ Icc 2 N,
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hkm_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
    have hskm : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hkmpos
    have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have hsq : (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 := (Real.sq_sqrt hkpos.le).symm
      conv_lhs => rw [hsq, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos hsk]
    have hdiff_eq :
        1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
      have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
      have hsqdiff :
          (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
        calc
          (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
              (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))
              = Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 := by ring
          _ = (k : ℝ) - ((k - 1 : ℕ) : ℝ) := by
                rw [Real.sq_sqrt hkpos.le, Real.sq_sqrt hkmpos.le]
          _ = 1 := by linarith [hkm_cast]
      field_simp [hsk.ne', hskm.ne', hsum_pos.ne']
      linarith
    have hsk_le : Real.sqrt (k : ℝ) ≤ 3 * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt ((k - 1 : ℕ) : ℝ))]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt hkmpos.le, hkm_cast]
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    have hnum_le :
        Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
          2 / (Real.sqrt (k : ℝ) * ((k : ℝ) - 1)) := by
      have h1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
          (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hlog_le (by nlinarith)
      have h2 : (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) =
          2 / (Real.sqrt (k : ℝ) * ((k : ℝ) - 1)) := by
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
        field_simp [hsk.ne', show (k : ℝ) - 1 ≠ 0 by linarith [hkm_cast, hkmpos]]
        nlinarith
      linarith
    refine hnum_le.trans ?_
    rw [hdiff_eq]
    have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
    have hdenom1 : 0 < Real.sqrt (k : ℝ) * ((k : ℝ) - 1) := by
      rw [← hkm_cast]; positivity
    have hdenom2 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by positivity
    rw [mul_one_div, div_le_div_iff₀ hdenom1 hdenom2]
    have hsqkm : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Real.mul_self_sqrt hkmpos.le, hkm_cast]
    have hprod_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ 3 * ((k : ℝ) - 1) := by
      nlinarith [hsk_le, hsqkm, hskm]
    nlinarith [hprod_le, hsqkm, hsk]
  have htel :
      (∑ k ∈ Icc 2 N, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ))) ≤ 1 := by
    clear hterm
    induction N with
    | zero => simp
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · have hn1 : 1 ≤ n := by omega
        by_cases hn2 : n = 1
        · subst hn2
          have hI : Icc 2 2 = {2} := by decide
          rw [hI, sum_singleton]
          simp only [show 2 - 1 = 1 by decide, Nat.cast_one, Real.sqrt_one, div_one]
          linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (2 : ℝ) by positivity]
        · have hge2 : 2 ≤ n := by omega
          have hstep :
              (∑ k ∈ Icc 2 (n + 1), (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ))) =
                1 - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
            clear ih hn hn1 hn2
            induction n, hge2 using Nat.le_induction with
            | base =>
              have hI : Icc 2 3 = {2, 3} := by decide
              rw [hI, sum_pair (by decide : (2 : ℕ) ≠ 3)]
              simp only [show 2 - 1 = 1 by decide, show 3 - 1 = 2 by decide, Nat.cast_one,
                Real.sqrt_one, div_one]
              ring
            | succ m hm ihm =>
              rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1 + 1), ihm]
              simp only [Nat.add_sub_cancel]
              ring
          rw [hstep]
          linarith [show (0 : ℝ) ≤ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) by positivity]
  calc
    (∑ k ∈ Icc 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)))
        ≤ ∑ k ∈ Icc 2 N, 8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = 8 * ∑ k ∈ Icc 2 N, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
          rw [Finset.mul_sum]
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left htel (by norm_num)
    _ = 8 := mul_one 8

private noncomputable def mertens (N : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma log_factorial_eq_sum_primes (N : ℕ) :
    Real.log ((N.factorial : ℕ) : ℝ) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hprod := Nat.prod_factorization_pow_eq_self hne
  have hsupp : N.factorial.factorization.support ⊆ (Icc 1 N).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.one_lt.le, ?_⟩, hp.1⟩
    exact (hp.1.dvd_factorial.mp hp.2.1)
  have heq : (N.factorial : ℕ) = ∏ p ∈ (Icc 1 N).filter Nat.Prime, p ^ (N.factorial.factorization p) := by
    conv_lhs => rw [← hprod, Finsupp.prod]
    exact Finset.prod_subset hsupp (f := fun p => p ^ N.factorial.factorization p) fun p _ hnot => by
      have : N.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [this, pow_zero]
  conv_lhs => rw [heq]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
    exact_mod_cast (pow_pos hp_pos _).ne'

private lemma mertens_first {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) - 9 ≤ mertens N ∧ mertens N ≤ Real.log (N : ℝ) + 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_eq := log_factorial_eq_sum_primes N
  constructor
  · -- Lower bound: N log N - N ≤ log(N!) ≤ N * mertens N + 8 * N
    have hupper :
        Real.log ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) * mertens N + 8 * (N : ℝ) := by
      rw [hfac_eq]
      have hterm : ∀ p ∈ (Icc 1 N).filter Nat.Prime,
          ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
            (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro p hp
        have hpr : p.Prime := (mem_filter.mp hp).2
        have hp2 : 2 ≤ p := hpr.two_le
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hpmpos : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        have hle_nat : N.factorial.factorization p ≤ N / (p - 1) :=
          Nat.factorization_factorial_le_div_pred hpr N
        have hle_div : ((N.factorial.factorization p : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
          have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
            exact_mod_cast hle_nat
          have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) :=
            Nat.cast_div_le
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h2
          exact h1.trans h2
        have hsplit : (N : ℝ) / ((p : ℝ) - 1) =
            (N : ℝ) / (p : ℝ) + (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hppos.ne', hpmpos.ne']
          ring
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        calc
          ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
              ≤ ((N : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right hle_div hlogp
          _ = (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
                (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
                rw [hsplit]; ring
      have hsub : (Icc 1 N).filter Nat.Prime ⊆ Icc 2 N := by
        intro p hp
        obtain ⟨hI, hpr⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨hpr.two_le, (mem_Icc.mp hI).2⟩
      have hsum_err :
          (∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (sum_log_div_mul_pred_le N)
        intro k hk _
        have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
        exact div_nonneg hlogk (by nlinarith)
      calc
        ∑ p ∈ (Icc 1 N).filter Nat.Prime,
            ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
            ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime,
                ((N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
                  (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
              Finset.sum_le_sum hterm
        _ = (N : ℝ) * mertens N +
              (N : ℝ) * ∑ p ∈ (Icc 1 N).filter Nat.Prime,
                Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              rfl
        _ ≤ (N : ℝ) * mertens N + (N : ℝ) * 8 := by
              linarith [mul_le_mul_of_nonneg_left hsum_err hNpos.le]
        _ = (N : ℝ) * mertens N + 8 * (N : ℝ) := by ring
    have hlow := log_factorial_lower hN
    nlinarith
  · -- Upper bound: N * mertens N - thetaN N ≤ log(N!) ≤ N log N
    have hlower :
        (N : ℝ) * mertens N - thetaN N ≤ Real.log ((N.factorial : ℕ) : ℝ) := by
      rw [hfac_eq]
      have hterm : ∀ p ∈ (Icc 1 N).filter Nat.Prime,
          (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) ≤
            ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
        intro p hp
        have hpr : p.Prime := (mem_filter.mp hp).2
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        have hge_nat : N / p ≤ N.factorial.factorization p := by
          rw [Nat.factorization_factorial hpr (Nat.lt_add_one (Nat.log p N))]
          by_cases hpN : p ≤ N
          · have h1mem : 1 ∈ Ico 1 (Nat.log p N + 1) := by
              rw [mem_Ico]
              exact ⟨le_rfl, Nat.lt_succ_of_le (Nat.log_pos hpr.one_lt hpN)⟩
            have hle := Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
            simpa using hle
          · have : N / p = 0 := Nat.div_eq_of_lt (by omega)
            omega
        have hdiv_ge : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
          have hmod : N < (N / p + 1) * p := by
            have := Nat.mod_lt N hpr.pos
            have := Nat.div_add_mod N p
            nlinarith
          have hmodR : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hmod
          rw [sub_le_iff_le_add, div_le_iff₀ hppos]
          linarith
        have hge_R : (N : ℝ) / (p : ℝ) - 1 ≤ ((N.factorial.factorization p : ℕ) : ℝ) :=
          hdiv_ge.trans (by exact_mod_cast hge_nat)
        calc
          (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
              = ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
          _ ≤ ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right hge_R hlogp
      calc
        (N : ℝ) * mertens N - thetaN N
            = ∑ p ∈ (Icc 1 N).filter Nat.Prime,
                ((N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)) := by
              unfold mertens thetaN
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime,
              ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) :=
              Finset.sum_le_sum hterm
    have hth : thetaN N ≤ 2 * (N : ℝ) := by
      have h1 := thetaN_le N
      have h2 := log_two_lt
      nlinarith
    have hup := log_factorial_upper (N := N)
    nlinarith

private noncomputable def primeSet (x : ℕ) (a b : ℝ) : Finset ℕ :=
  let L := Real.log (x : ℝ)
  (Icc 1 x).filter fun p => p.Prime ∧ a * L < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ b * L

private lemma prime_measure_le {x : ℕ} (hx : 3 ≤ x) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let L := Real.log (x : ℝ)
    (∑ p ∈ primeSet x a b, Real.log (p : ℝ) / (L * (p : ℝ))) ≤ (b - a) + 12 / L := by
  intro L
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hLpos : 0 < L := Real.log_pos hx1
  set A : ℕ := ⌊Real.exp (a * L)⌋₊
  set B : ℕ := ⌊Real.exp (b * L)⌋₊
  have hA1 : 1 ≤ A := Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg ha hLpos.le))
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hLpos.le))
  have hB1 : 1 ≤ B := hA1.trans hAB
  have hBx : B ≤ x := by
    have h1 : Real.exp (b * L) ≤ (x : ℝ) := by
      calc
        Real.exp (b * L) ≤ Real.exp (1 * L) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hLpos.le)
        _ = (x : ℝ) := by rw [one_mul]; exact Real.exp_log hxpos
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hset : primeSet x a b =
      ((Icc 1 B).filter Nat.Prime) \ ((Icc 1 A).filter Nat.Prime) := by
    ext p
    simp only [primeSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, _⟩, hpr, hlo, hhi⟩
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_le_exp : (p : ℝ) ≤ Real.exp (b * L) := by
        rw [← Real.exp_log hppos]
        exact Real.exp_le_exp.mpr hhi
      have hexp_lt_p : Real.exp (a * L) < (p : ℝ) := by
        rw [← Real.exp_log hppos]
        exact Real.exp_lt_exp.mpr hlo
      have hpB : p ≤ B := Nat.le_floor hp_le_exp
      have hAp : A < p := (Nat.floor_lt (Real.exp_pos _).le).mpr hexp_lt_p
      exact ⟨⟨⟨hp1, hpB⟩, hpr⟩, fun h => by omega⟩
    · rintro ⟨⟨⟨hp1, hpB⟩, hpr⟩, hnot⟩
      have hAp : A < p := by
        by_contra hle
        exact hnot ⟨⟨hp1, by omega⟩, hpr⟩
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_le_exp : (p : ℝ) ≤ Real.exp (b * L) :=
        (Nat.cast_le.mpr hpB).trans (Nat.floor_le (Real.exp_pos _).le)
      have hexp_lt_p : Real.exp (a * L) < (p : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hAp)
      have hlo : a * L < Real.log (p : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hexp_lt_p
        rwa [Real.log_exp] at this
      have hhi : Real.log (p : ℝ) ≤ b * L := by
        have := Real.log_le_log hppos hp_le_exp
        rwa [Real.log_exp] at this
      exact ⟨⟨hp1, hpB.trans hBx⟩, hpr, hlo, hhi⟩
  have hsub : (Icc 1 A).filter Nat.Prime ⊆ (Icc 1 B).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hAB⟩, hp.2⟩
  have hsum_eq :
      (∑ p ∈ primeSet x a b, Real.log (p : ℝ) / (L * (p : ℝ))) =
        (mertens B - mertens A) / L := by
    rw [hset]
    have h1 : (∑ p ∈ ((Icc 1 B).filter Nat.Prime) \ ((Icc 1 A).filter Nat.Prime),
        Real.log (p : ℝ) / (L * (p : ℝ))) =
        (∑ p ∈ ((Icc 1 B).filter Nat.Prime) \ ((Icc 1 A).filter Nat.Prime),
          Real.log (p : ℝ) / (p : ℝ)) / L := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h1]
    congr 1
    unfold mertens
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hsum_eq]
  have hmB := (mertens_first hB1).2
  have hmA := (mertens_first hA1).1
  have hlogB : Real.log (B : ℝ) ≤ b * L := by
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have := Real.log_le_log hBpos (Nat.floor_le (Real.exp_pos _).le)
    rwa [Real.log_exp] at this
  have hlogA : a * L - 1 ≤ Real.log (A : ℝ) := by
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    have h2A : Real.exp (a * L) ≤ 2 * (A : ℝ) := by
      have h1 : Real.exp (a * L) < (A : ℝ) + 1 := Nat.lt_floor_add_one _
      have hA1R : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) h2A
    rw [Real.log_exp, Real.log_mul (by norm_num) hApos.ne'] at hlog
    linarith [log_two_lt]
  have hnum : mertens B - mertens A ≤ (b - a) * L + 12 := by linarith
  calc
    (mertens B - mertens A) / L ≤ ((b - a) * L + 12) / L :=
      div_le_div_of_nonneg_right hnum hLpos.le
    _ = (b - a) + 12 / L := by field_simp [hLpos.ne']

/- ### Section 2: Master 1D Antitone Prime Summation Lemma -/

private lemma sum_by_parts_antitone {m : ℕ} (a : ℝ) (α w φ : Fin m → ℝ)
    (hα_mono : ∀ i j : Fin m, i ≤ j → α i ≤ α j)
    (hα_lo : ∀ i : Fin m, a ≤ α i)
    (hφ_anti : ∀ i j : Fin m, i ≤ j → φ j ≤ φ i)
    (hφ_nonneg : ∀ i : Fin m, 0 ≤ φ i)
    (C : ℝ)
    (hM : ∀ k : Fin m, (∑ j ∈ Finset.univ.filter (· ≤ k), w j) ≤ (α k - a) + C) :
    (∑ k : Fin m, φ k * w k) ≤
      (∑ k : Fin m, φ k * (α k - if h : 0 < k.val then α ⟨k.val - 1, by omega⟩ else a)) +
        (if h : 0 < m then C * φ ⟨0, h⟩ else 0) := by
  induction m with
  | zero => simp
  | succ n =>
    -- Direct finite summation by parts on Fin (n + 1)
    let M : Fin (n + 1) → ℝ := fun k => ∑ j ∈ Finset.univ.filter (· ≤ k), w j
    let A : Fin (n + 1) → ℝ := fun k => α k - a
    have hw_eq : ∀ k : Fin (n + 1),
        w k = M k - (if h : 0 < k.val then M ⟨k.val - 1, by omega⟩ else 0) := by
      intro k
      split_ifs with hk
      · let prev : Fin (n + 1) := ⟨k.val - 1, by omega⟩
        have hpart : Finset.univ.filter (· ≤ k) =
            insert k (Finset.univ.filter (· ≤ prev)) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff, prev]
          omega
        have hnot : k ∉ Finset.univ.filter (· ≤ prev) := by
          simp only [mem_filter, mem_univ, true_and, Fin.le_def, prev]
          omega
        dsimp [M]
        rw [hpart, Finset.sum_insert hnot]
        ring
      · have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hk0
        have hs : Finset.univ.filter (· ≤ (0 : Fin (n + 1))) = {0} := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.ext_iff,
            Fin.val_zero]
          omega
        dsimp [M]
        rw [hs, sum_singleton, sub_zero]
    have hA_eq : ∀ k : Fin (n + 1),
        (α k - if h : 0 < k.val then α ⟨k.val - 1, by omega⟩ else a) =
          A k - (if h : 0 < k.val then A ⟨k.val - 1, by omega⟩ else 0) := by
      intro k; split_ifs <;> dsimp [A] <;> ring
    -- General Abel summation identity for any sequence X : Fin (n + 1) → ℝ
    have habel : ∀ X : Fin (n + 1) → ℝ,
        (∑ k : Fin (n + 1), φ k * (X k - if h : 0 < k.val then X ⟨k.val - 1, by omega⟩ else 0)) =
          φ ⟨n, Nat.lt_succ_self n⟩ * X ⟨n, Nat.lt_succ_self n⟩ +
            ∑ i : Fin n, (φ ⟨i.val, by omega⟩ - φ ⟨i.val + 1, by omega⟩) * X ⟨i.val, by omega⟩ := by
      intro X
      have h1 :
          (∑ k : Fin (n + 1), φ k * (X k - if h : 0 < k.val then X ⟨k.val - 1, by omega⟩ else 0)) =
            (∑ k : Fin (n + 1), φ k * X k) -
              ∑ k : Fin (n + 1), φ k * (if h : 0 < k.val then X ⟨k.val - 1, by omega⟩ else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add, Fin.val_succ,
        Nat.succ_pos', Nat.add_sub_cancel]
      have hcast : ∀ i : Fin n,
          (i.castSucc : Fin (n + 1)) = ⟨i.val, by omega⟩ := fun _ => rfl
      have hsucc : ∀ i : Fin n,
          (i.succ : Fin (n + 1)) = ⟨i.val + 1, by omega⟩ := fun _ => rfl
      have hlast : (Fin.last n : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := rfl
      simp_rw [hcast, hsucc, hlast, sub_mul, Finset.sum_sub_distrib]
      ring
    have hlhs : (∑ k : Fin (n + 1), φ k * w k) =
        φ ⟨n, Nat.lt_succ_self n⟩ * M ⟨n, Nat.lt_succ_self n⟩ +
          ∑ i : Fin n, (φ ⟨i.val, by omega⟩ - φ ⟨i.val + 1, by omega⟩) * M ⟨i.val, by omega⟩ := by
      rw [← habel M]
      exact Finset.sum_congr rfl fun k _ => by rw [hw_eq k]
    have hrhs_A :
        (∑ k : Fin (n + 1), φ k * (α k - if h : 0 < k.val then α ⟨k.val - 1, by omega⟩ else a)) =
          φ ⟨n, Nat.lt_succ_self n⟩ * A ⟨n, Nat.lt_succ_self n⟩ +
            ∑ i : Fin n, (φ ⟨i.val, by omega⟩ - φ ⟨i.val + 1, by omega⟩) * A ⟨i.val, by omega⟩ := by
      rw [← habel A]
      exact Finset.sum_congr rfl fun k _ => by rw [hA_eq k]
    have htelC :
        φ ⟨n, Nat.lt_succ_self n⟩ * C +
          ∑ i : Fin n, (φ ⟨i.val, by omega⟩ - φ ⟨i.val + 1, by omega⟩) * C =
        C * φ ⟨0, Nat.zero_lt_succ n⟩ := by
      have := habel (fun _ => C)
      have hzero :
          (∑ k : Fin (n + 1), φ k * (C - if h : 0 < k.val then C else 0)) =
            C * φ ⟨0, Nat.zero_lt_succ n⟩ := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero, Fin.val_succ,
          Nat.succ_pos', sub_self, mul_zero, sum_const_zero, add_zero]
        change φ ⟨0, Nat.zero_lt_succ n⟩ * C = C * φ ⟨0, Nat.zero_lt_succ n⟩
        ring
      linarith
    rw [hlhs, hrhs_A, dif_pos (Nat.zero_lt_succ n)]
    have hterm_le : ∀ i : Fin n,
        (φ ⟨i.val, by omega⟩ - φ ⟨i.val + 1, by omega⟩) * M ⟨i.val, by omega⟩ ≤
          (φ ⟨i.val, by omega⟩ - φ ⟨i.val + 1, by omega⟩) * (A ⟨i.val, by omega⟩ + C) := by
      intro i
      have hdiff : 0 ≤ φ ⟨i.val, by omega⟩ - φ ⟨i.val + 1, by omega⟩ :=
        sub_nonneg.mpr (hφ_anti _ _ (Fin.mk_le_mk.mpr (Nat.le_succ i.val)))
      exact mul_le_mul_of_nonneg_left (hM ⟨i.val, by omega⟩) hdiff
    have hlast_le :
        φ ⟨n, Nat.lt_succ_self n⟩ * M ⟨n, Nat.lt_succ_self n⟩ ≤
          φ ⟨n, Nat.lt_succ_self n⟩ * (A ⟨n, Nat.lt_succ_self n⟩ + C) :=
      mul_le_mul_of_nonneg_left (hM ⟨n, Nat.lt_succ_self n⟩) (hφ_nonneg _)
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ univ) => hterm_le i
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum_le hlast_le
    linarith [htelC, hsum_le, hlast_le]

private lemma sum_antitone_prime_le {x : ℕ} (hx : 3 ≤ x) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {φ : ℝ → ℝ} (hanti : AntitoneOn φ (Set.Icc a b))
    (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ φ t) :
    let L := Real.log (x : ℝ)
    (∑ p ∈ primeSet x a b, φ (Real.log (p : ℝ) / L) * (Real.log (p : ℝ) / (L * (p : ℝ)))) ≤
      (∫ t in a..b, φ t) + (12 / L) * φ a := by
  intro L
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hLpos : 0 < L := Real.log_pos hx1
  have hint : IntervalIntegrable φ volume a b := by
    apply AntitoneOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  set S := primeSet x a b
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let α : Fin S.card → ℝ := fun k => Real.log ((e k : ℕ) : ℝ) / L
  let w : Fin S.card → ℝ := fun k => Real.log ((e k : ℕ) : ℝ) / (L * ((e k : ℕ) : ℝ))
  have hα_mem : ∀ k : Fin S.card, α k ∈ Set.Ioc a b := by
    intro k
    have hmem : (e k : ℕ) ∈ primeSet x a b := (e k).2
    obtain ⟨_, _, hlo, hhi⟩ := mem_filter.mp hmem
    exact ⟨(lt_div_iff₀ hLpos).mpr hlo, (div_le_iff₀ hLpos).mpr hhi⟩
  have hα_mono : ∀ i j : Fin S.card, i ≤ j → α i ≤ α j := by
    intro i j hij
    have he_le : (e i : ℕ) ≤ (e j : ℕ) := e.monotone hij
    have hipos : (0 : ℝ) < ((e i : ℕ) : ℝ) := by
      have := (mem_filter.mp (e i).2).2.1.pos
      exact_mod_cast this
    exact div_le_div_of_nonneg_right (Real.log_le_log hipos (by exact_mod_cast he_le)) hLpos.le
  have hM : ∀ k : Fin S.card,
      (∑ j ∈ Finset.univ.filter (· ≤ k), w j) ≤ (α k - a) + 12 / L := by
    intro k
    have hsub : (Finset.univ.filter (· ≤ k)).image (fun j : Fin S.card => (e j : ℕ)) ⊆
        primeSet x a (α k) := by
      intro p hp
      rcases mem_image.mp hp with ⟨j, hj, rfl⟩
      have hjk : j ≤ k := (mem_filter.mp hj).2
      have hmem := (e j).2
      obtain ⟨hI, hpr, hlo, _⟩ := mem_filter.mp hmem
      refine mem_filter.mpr ⟨hI, hpr, hlo, ?_⟩
      have := hα_mono j k hjk
      exact (div_le_iff₀ hLpos).mp this
    have hinj : Set.InjOn (fun j : Fin S.card => (e j : ℕ))
        (Finset.univ.filter (· ≤ k) : Set (Fin S.card)) := fun i _ j _ h =>
      e.injective (Subtype.ext h)
    have hsum_eq :
        (∑ j ∈ Finset.univ.filter (· ≤ k), w j) =
          ∑ p ∈ (Finset.univ.filter (· ≤ k)).image (fun j : Fin S.card => (e j : ℕ)),
            Real.log (p : ℝ) / (L * (p : ℝ)) := by
      rw [Finset.sum_image hinj]
    rw [hsum_eq]
    have hle1 :
        (∑ p ∈ (Finset.univ.filter (· ≤ k)).image (fun j : Fin S.card => (e j : ℕ)),
          Real.log (p : ℝ) / (L * (p : ℝ))) ≤
          ∑ p ∈ primeSet x a (α k), Real.log (p : ℝ) / (L * (p : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      have hpr := (mem_filter.mp hp).2.1
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      positivity
    exact hle1.trans (prime_measure_le hx ha (hα_mem k).1.le ((hα_mem k).2.trans hb))
  have hsum_reindex :
      (∑ p ∈ S, φ (Real.log (p : ℝ) / L) * (Real.log (p : ℝ) / (L * (p : ℝ)))) =
        ∑ k : Fin S.card, (φ (α k)) * w k := by
    rw [← Finset.sum_attach S]
    symm
    exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
  rw [hsum_reindex]
  have hparts := sum_by_parts_antitone a α w (fun k => φ (α k)) hα_mono
    (fun k => (hα_mem k).1.le)
    (fun i j hij => hanti ⟨(hα_mem i).1.le, (hα_mem i).2⟩ ⟨(hα_mem j).1.le, (hα_mem j).2⟩
      (hα_mono i j hij))
    (fun k => hnonneg (α k) ⟨(hα_mem k).1.le, (hα_mem k).2⟩)
    (12 / L) hM
  refine hparts.trans ?_
  have hC_le : (if h : 0 < S.card then 12 / L * φ (α ⟨0, h⟩) else 0) ≤ 12 / L * φ a := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left
        (hanti ⟨le_rfl, hab⟩ ⟨(hα_mem ⟨0, h⟩).1.le, (hα_mem ⟨0, h⟩).2⟩ (hα_mem ⟨0, h⟩).1.le)
        (by positivity)
    · exact mul_nonneg (by positivity) (hnonneg a ⟨le_rfl, hab⟩)
  have hriem :
      (∑ k : Fin S.card,
          φ (α k) * (α k - if h : 0 < k.val then α ⟨k.val - 1, by omega⟩ else a)) ≤
        ∫ t in a..b, φ t := by
    have hstep : ∀ k : Fin S.card,
        let prev := if h : 0 < k.val then α ⟨k.val - 1, by omega⟩ else a
        φ (α k) * (α k - prev) ≤ ∫ t in prev..(α k), φ t := by
      intro k prev
      have hprev_le : prev ≤ α k := by
        dsimp [prev]
        split_ifs with hk
        · exact hα_mono ⟨k.val - 1, by omega⟩ k (Fin.mk_le_mk.mpr (by omega))
        · exact (hα_mem k).1.le
      have hprev_ge : a ≤ prev := by
        dsimp [prev]
        split_ifs with hk
        · exact (hα_mem ⟨k.val - 1, by omega⟩).1.le
        · exact le_rfl
      have hsub_int : IntervalIntegrable φ volume prev (α k) :=
        hint.mono_set (by
          rw [Set.uIcc_of_le hprev_le, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc hprev_ge (hα_mem k).2)
      have hconst : φ (α k) * (α k - prev) = ∫ _t in prev..(α k), φ (α k) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hprev_le intervalIntegrable_const hsub_int ?_
      intro t ht
      exact hanti ⟨hprev_ge.trans ht.1, ht.2.trans (hα_mem k).2⟩
        ⟨(hα_mem k).1.le, (hα_mem k).2⟩ ht.2
    have hsum_int :
        (∑ k : Fin S.card,
          ∫ t in (if h : 0 < k.val then α ⟨k.val - 1, by omega⟩ else a)..(α k), φ t) ≤
        ∫ t in a..b, φ t := by
      by_cases h0 : S.card = 0
      · have : IsEmpty (Fin S.card) := by rw [h0]; infer_instance
        rw [Fintype.sum_empty]
        exact intervalIntegral.integral_nonneg hab fun t ht => hnonneg t ht
      · have hpos : 0 < S.card := Nat.pos_of_ne_zero h0
        have hadj : ∀ m : ℕ, (hm : m < S.card) →
            (∑ k ∈ Finset.univ.filter (fun k : Fin S.card => k.val ≤ m),
              ∫ t in (if h : 0 < k.val then α ⟨k.val - 1, by omega⟩ else a)..(α k), φ t) =
            ∫ t in a..(α ⟨m, hm⟩), φ t := by
          intro m hm
          induction m with
          | zero =>
            have hs : Finset.univ.filter (fun k : Fin S.card => k.val ≤ 0) = {⟨0, hpos⟩} := by
              ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
            rw [hs, sum_singleton]
            simp
          | succ m ihm =>
            have hpart : Finset.univ.filter (fun k : Fin S.card => k.val ≤ m + 1) =
                insert ⟨m + 1, hm⟩
                  (Finset.univ.filter (fun k : Fin S.card => k.val ≤ m)) := by
              ext k
              simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
              omega
            have hnot : (⟨m + 1, hm⟩ : Fin S.card) ∉
                Finset.univ.filter (fun k : Fin S.card => k.val ≤ m) := by
              simp only [mem_filter, mem_univ, true_and]; omega
            rw [hpart, Finset.sum_insert hnot, ihm (by omega)]
            simp only [Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel]
            rw [add_comm]
            have hi1 : IntervalIntegrable φ volume a (α ⟨m, by omega⟩) :=
              hint.mono_set (by
                have hmem' := hα_mem ⟨m, by omega⟩
                rw [Set.uIcc_of_le hmem'.1.le, Set.uIcc_of_le hab]
                exact Set.Icc_subset_Icc le_rfl hmem'.2)
            have hi2 : IntervalIntegrable φ volume (α ⟨m, by omega⟩) (α ⟨m + 1, hm⟩) :=
              hint.mono_set (by
                have hmem1 := hα_mem ⟨m, by omega⟩
                have hmem2 := hα_mem ⟨m + 1, hm⟩
                have hle12 : α ⟨m, by omega⟩ ≤ α ⟨m + 1, hm⟩ :=
                  hα_mono _ _ (by simp [Fin.le_def])
                rw [Set.uIcc_of_le hle12, Set.uIcc_of_le hab]
                exact Set.Icc_subset_Icc hmem1.1.le hmem2.2)
            exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hall := hadj (S.card - 1) (by omega)
        have huniv : Finset.univ.filter (fun k : Fin S.card => k.val ≤ S.card - 1) = Finset.univ := by
          ext k; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
        rw [huniv] at hall
        rw [hall]
        set last := α ⟨S.card - 1, by omega⟩
        have hlast_mem := hα_mem ⟨S.card - 1, by omega⟩
        have hi1 : IntervalIntegrable φ volume a last :=
          hint.mono_set (by
            rw [Set.uIcc_of_le hlast_mem.1.le, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc le_rfl hlast_mem.2)
        have hi2 : IntervalIntegrable φ volume last b :=
          hint.mono_set (by
            rw [Set.uIcc_of_le hlast_mem.2, Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc hlast_mem.1.le le_rfl)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have htail : 0 ≤ ∫ t in last..b, φ t :=
          intervalIntegral.integral_nonneg hlast_mem.2 fun t ht =>
            hnonneg t ⟨hlast_mem.1.le.trans ht.1, ht.2⟩
        linarith
    exact (Finset.sum_le_sum fun k _ => hstep k).trans hsum_int
  linarith

/- ### Section 3: Exact Kernels `H(p)`, `H(p*q)`, `Φ`, and `G` -/

private noncomputable def Qfn (m : ℕ) (t : ℝ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d : ℝ) * (max (t - Real.log (d : ℝ)) 0) ^ 2

private noncomputable def Hfn (L : ℝ) (m : ℕ) : ℝ :=
  let F := fun t => Qfn m (t * L) / L ^ 2
  max (F (1 / 2) - F (min (Real.log (m : ℝ) / L - 1 / 2) (1 / 2))) 0

private lemma Qfn_prime {p : ℕ} (hp : p.Prime) (t : ℝ) :
    Qfn p t = (max t 0) ^ 2 - (max (t - Real.log (p : ℝ)) 0) ^ 2 := by
  unfold Qfn
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp [moebius_apply_prime hp]
  ring

private lemma Qfn_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (t : ℝ) :
    Qfn (p * q) t =
      (max t 0) ^ 2 - (max (t - Real.log (p : ℝ)) 0) ^ 2 -
        (max (t - Real.log (q : ℝ)) 0) ^ 2 +
        (max (t - Real.log (p : ℝ) - Real.log (q : ℝ)) 0) ^ 2 := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hdiv : (p * q).divisors = {1, p, q, p * q} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, _⟩
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨k, rfl⟩
        have hkq : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
        rcases (Nat.dvd_prime hq).mp hkq with hk1 | hkq_eq
        · right; left; rw [hk1]; ring
        · right; right; right; rw [hkq_eq]
      · have hcop_pd : p.Coprime d := (hp.coprime_iff_not_dvd).mpr hpd
        have hdq : d ∣ q := hcop_pd.symm.dvd_of_dvd_mul_left hd
        rcases (Nat.dvd_prime hq).mp hdq with hd1 | hdq_eq
        · left; exact hd1
        · right; right; left; exact hdq_eq
    · rintro (hd | hd | hd | hd) <;> rw [hd]
      · exact ⟨one_dvd _, (mul_pos hp.pos hq.pos).ne'⟩
      · exact ⟨dvd_mul_right p q, (mul_pos hp.pos hq.pos).ne'⟩
      · exact ⟨dvd_mul_left q p, (mul_pos hp.pos hq.pos).ne'⟩
      · exact ⟨dvd_rfl, (mul_pos hp.pos hq.pos).ne'⟩
  have hμpq : μ (p * q) = 1 := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop,
      moebius_apply_prime hp, moebius_apply_prime hq]
    norm_num
  have hlogpq : Real.log ((p * q : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)]
  have h1_not : (1 : ℕ) ∉ ({p, q, p * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hp.ne_one.symm, hq.ne_one.symm, by
      intro h; have := Nat.eq_one_of_mul_eq_one_right h.symm; exact hp.ne_one this⟩
  have hp_not : p ∉ ({q, p * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hpq, fun h => ?_⟩
    have hq1 : q = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using h.symm)
    exact hq.ne_one hq1
  have hq_not : q ∉ ({p * q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    intro h
    have hp1 : p = 1 := Nat.eq_of_mul_eq_mul_right hq.pos (by simpa using h.symm)
    exact hp.ne_one hp1
  unfold Qfn
  rw [hdiv, Finset.sum_insert h1_not, Finset.sum_insert hp_not, Finset.sum_insert hq_not,
    Finset.sum_singleton]
  simp only [Nat.cast_one, Real.log_one, sub_zero, moebius_apply_one,
    moebius_apply_prime hp, moebius_apply_prime hq, hμpq, hlogpq]
  push_cast
  have hsub : t - (Real.log (p : ℝ) + Real.log (q : ℝ)) =
      t - Real.log (p : ℝ) - Real.log (q : ℝ) := by ring
  rw [hsub]
  ring

private lemma Hfn_prime {L : ℝ} (hL : 0 < L) {p : ℕ} (hp : p.Prime)
    (hhi : Real.log (p : ℝ) / L ≤ 1) :
    let α := Real.log (p : ℝ) / L
    Hfn L p = (1 - α) * α := by
  intro α
  have hα0 : 0 < α := div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) hL
  have hlogp : Real.log (p : ℝ) = α * L := (div_eq_iff hL.ne').mp rfl
  have hF : ∀ t : ℝ, Qfn p (t * L) / L ^ 2 = (max t 0) ^ 2 - (max (t - α) 0) ^ 2 := by
    intro t
    rw [Qfn_prime hp, hlogp]
    have h1 : max (t * L) 0 = max t 0 * L := by
      rw [max_mul_of_nonneg t 0 hL.le, zero_mul]
    have h2 : max (t * L - α * L) 0 = max (t - α) 0 * L := by
      rw [show t * L - α * L = (t - α) * L by ring, max_mul_of_nonneg (t - α) 0 hL.le, zero_mul]
    rw [h1, h2, mul_pow, mul_pow]
    field_simp [hL.ne']
  unfold Hfn
  dsimp only
  rw [hF (1 / 2), hF (min (Real.log (p : ℝ) / L - 1 / 2) (1 / 2))]
  change max ((max (1 / 2 : ℝ) 0) ^ 2 - (max (1 / 2 - α) 0) ^ 2 -
    ((max (min (α - 1 / 2) (1 / 2)) 0) ^ 2 - (max (min (α - 1 / 2) (1 / 2) - α) 0) ^ 2)) 0 =
    (1 - α) * α
  have hmin : min (α - 1 / 2) (1 / 2) = α - 1 / 2 := min_eq_left (by linarith)
  rw [hmin]
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
    max_eq_right (by linarith : α - 1 / 2 - α ≤ 0)]
  rcases le_total α (1 / 2) with hle | hge
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - α),
      max_eq_right (by linarith : α - 1 / 2 ≤ 0)]
    have heq : (1 / 2 : ℝ) ^ 2 - (1 / 2 - α) ^ 2 - (0 ^ 2 - 0 ^ 2) = (1 - α) * α := by ring
    rw [heq, max_eq_left (by nlinarith)]
  · rw [max_eq_right (by linarith : 1 / 2 - α ≤ 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ α - 1 / 2)]
    have heq : (1 / 2 : ℝ) ^ 2 - 0 ^ 2 - ((α - 1 / 2) ^ 2 - 0 ^ 2) = (1 - α) * α := by ring
    rw [heq, max_eq_left (by nlinarith)]

private noncomputable def Phi (a b : ℝ) : ℝ :=
  if a + b ≤ 1 / 2 then 2
  else if b < 1 / 2 then 2 - 2 * (a + b - 1 / 2) ^ 2 / (a * b)
  else 2 * (1 - a - b) / b

private lemma Phi_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hsum : a + b ≤ 1) :
    0 ≤ Phi a b := by
  unfold Phi
  split_ifs with h1 h2
  · norm_num
  · have hpos : 0 < a * b := mul_pos ha (ha.trans_le hab)
    rw [sub_nonneg, div_le_iff₀ hpos]
    have hx : 0 ≤ 1 / 2 - a := by linarith
    have hy : 0 ≤ 1 / 2 - b := by linarith
    have hxy : 1 / 2 - a + (1 / 2 - b) < 1 / 2 := by linarith
    nlinarith
  · have hb : 0 < b := by linarith
    exact div_nonneg (by linarith) hb.le

private lemma Phi_le_two {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Phi a b ≤ 2 := by
  unfold Phi
  split_ifs with h1 h2
  · exact le_rfl
  · have hpos : 0 < a * b := mul_pos ha (ha.trans_le hab)
    have hnn : 0 ≤ 2 * (a + b - 1 / 2) ^ 2 / (a * b) := by positivity
    linarith
  · have hb : 1 / 2 ≤ b := not_lt.mp h2
    rw [div_le_iff₀ (by linarith : 0 < b)]
    linarith

private lemma Hfn_semiprime {L : ℝ} (hL : 0 < L) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hhi : Real.log ((p * q : ℕ) : ℝ) / L ≤ 1) :
    let α := Real.log (p : ℝ) / L
    let β := Real.log (q : ℝ) / L
    Hfn L (p * q) = Phi α β * (α * β) := by
  intro α β
  have hα0 : 0 < α := div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) hL
  have hβ0 : 0 < β := div_pos (Real.log_pos (by exact_mod_cast hq.one_lt)) hL
  have hαβ : α < β := div_lt_div_of_pos_right
    (Real.log_lt_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq)) hL
  have hlogpq : Real.log ((p * q : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)]
  have hsum : α + β ≤ 1 := by
    dsimp [α, β]
    rw [← add_div, ← hlogpq]
    exact hhi
  have hα_half : α < 1 / 2 := by linarith
  have hlogp : Real.log (p : ℝ) = α * L := (div_eq_iff hL.ne').mp rfl
  have hlogq : Real.log (q : ℝ) = β * L := (div_eq_iff hL.ne').mp rfl
  have hF : ∀ t : ℝ, Qfn (p * q) (t * L) / L ^ 2 =
      (max t 0) ^ 2 - (max (t - α) 0) ^ 2 - (max (t - β) 0) ^ 2 + (max (t - α - β) 0) ^ 2 := by
    intro t
    rw [Qfn_semiprime hp hq hpq.ne, hlogp, hlogq]
    have h1 : max (t * L) 0 = max t 0 * L := by
      rw [max_mul_of_nonneg t 0 hL.le, zero_mul]
    have h2 : max (t * L - α * L) 0 = max (t - α) 0 * L := by
      rw [show t * L - α * L = (t - α) * L by ring, max_mul_of_nonneg (t - α) 0 hL.le, zero_mul]
    have h3 : max (t * L - β * L) 0 = max (t - β) 0 * L := by
      rw [show t * L - β * L = (t - β) * L by ring, max_mul_of_nonneg (t - β) 0 hL.le, zero_mul]
    have h4 : max (t * L - α * L - β * L) 0 = max (t - α - β) 0 * L := by
      rw [show t * L - α * L - β * L = (t - α - β) * L by ring,
        max_mul_of_nonneg (t - α - β) 0 hL.le, zero_mul]
    rw [h1, h2, h3, h4, mul_pow, mul_pow, mul_pow, mul_pow]
    field_simp [hL.ne']
  unfold Hfn
  dsimp only
  rw [hF (1 / 2), hF (min (Real.log ((p * q : ℕ) : ℝ) / L - 1 / 2) (1 / 2))]
  have hdiv_eq : Real.log ((p * q : ℕ) : ℝ) / L = α + β := by
    rw [hlogpq, add_div]
  rw [hdiv_eq, min_eq_left (by linarith : α + β - 1 / 2 ≤ 1 / 2)]
  have hnn : 0 ≤ Phi α β * (α * β) :=
    mul_nonneg (Phi_nonneg hα0 hαβ.le hsum) (mul_nonneg hα0.le hβ0.le)
  suffices hval :
      ((max (1 / 2 : ℝ) 0) ^ 2 - (max (1 / 2 - α) 0) ^ 2 -
        (max (1 / 2 - β) 0) ^ 2 + (max (1 / 2 - α - β) 0) ^ 2) -
      ((max (α + β - 1 / 2) 0) ^ 2 - (max (α + β - 1 / 2 - α) 0) ^ 2 -
        (max (α + β - 1 / 2 - β) 0) ^ 2 + (max (α + β - 1 / 2 - α - β) 0) ^ 2) =
      Phi α β * (α * β) by
    rw [hval, max_eq_left hnn]
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - α),
    max_eq_right (by linarith : α + β - 1 / 2 - β ≤ 0),
    max_eq_right (by linarith : α + β - 1 / 2 - α - β ≤ 0)]
  unfold Phi
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - β),
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - α - β),
      max_eq_right (by linarith : α + β - 1 / 2 ≤ 0),
      max_eq_right (by linarith : α + β - 1 / 2 - α ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - β),
      max_eq_right (by linarith : 1 / 2 - α - β ≤ 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ α + β - 1 / 2),
      max_eq_right (by linarith : α + β - 1 / 2 - α ≤ 0)]
    field_simp [hα0.ne', hβ0.ne']
    ring
  · rw [max_eq_right (by linarith : 1 / 2 - β ≤ 0),
      max_eq_right (by linarith : 1 / 2 - α - β ≤ 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ α + β - 1 / 2),
      max_eq_left (by linarith : (0 : ℝ) ≤ α + β - 1 / 2 - α)]
    field_simp [hβ0.ne']
    ring

private lemma Phi_antitone_right {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    AntitoneOn (Phi a) (Set.Icc a (1 - a)) := by
  -- Helper: check monotone increase of (a + b - 1/2)^2 / (a * b) in b on [max a (1/2 - a), 1/2]
  have hB : ∀ b₁ b₂ : ℝ, 0 < b₁ → b₁ ≤ b₂ → b₂ ≤ 1 / 2 → 1 / 2 ≤ a + b₁ →
      2 - 2 * (a + b₂ - 1 / 2) ^ 2 / (a * b₂) ≤ 2 - 2 * (a + b₁ - 1 / 2) ^ 2 / (a * b₁) := by
    intro b₁ b₂ hb₁ hb12 hb₂ hs1
    have hb₂pos : 0 < b₂ := hb₁.trans_le hb12
    rw [sub_le_sub_iff_left, div_le_div_iff₀ (mul_pos ha0 hb₁) (mul_pos ha0 hb₂pos)]
    have hfac :
        2 * (a + b₂ - 1 / 2) ^ 2 * (a * b₁) - 2 * (a + b₁ - 1 / 2) ^ 2 * (a * b₂) =
          2 * a * (b₂ - b₁) * (b₁ * b₂ - (a - 1 / 2) ^ 2) := by ring
    have hpos_prod : 0 ≤ b₁ * b₂ - (a - 1 / 2) ^ 2 := by
      have h1 : 1 / 2 - a ≤ b₁ := by linarith
      have h2 : 1 / 2 - a ≤ b₂ := by linarith
      have h3 : 0 ≤ 1 / 2 - a := by linarith
      nlinarith
    have : 0 ≤ 2 * a * (b₂ - b₁) * (b₁ * b₂ - (a - 1 / 2) ^ 2) := by
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hb12)) hpos_prod
    linarith
  have hC : ∀ b₁ b₂ : ℝ, 1 / 2 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 1 - a →
      2 * (1 - a - b₂) / b₂ ≤ 2 * (1 - a - b₁) / b₁ := by
    intro b₁ b₂ hb₁ hb12 hb₂
    rw [div_le_div_iff₀ (by linarith : 0 < b₂) (by linarith : 0 < b₁)]
    have h1a : 0 ≤ 1 - a := by linarith
    nlinarith
  have hBC_mid : 2 - 2 * (a + 1 / 2 - 1 / 2) ^ 2 / (a * (1 / 2)) = 2 * (1 - a - 1 / 2) / (1 / 2) := by
    field_simp [ha0.ne']; ring
  intro b₁ hb₁ b₂ hb₂ hb12
  rcases le_or_gt (a + b₁) (1 / 2) with h1A | h1gt
  · rw [show Phi a b₁ = 2 by unfold Phi; rw [if_pos h1A]]
    exact Phi_le_two ha0 hb₂.1
  · rcases lt_or_ge b₁ (1 / 2) with h1B | h1C
    · rcases lt_or_ge b₂ (1 / 2) with h2B | h2C
      · unfold Phi
        rw [if_neg (by linarith), if_pos h2B, if_neg h1gt.not_ge, if_pos h1B]
        exact hB b₁ b₂ (ha0.trans_le hb₁.1) hb12 h2B.le h1gt.le
      · have hstep1 := hB b₁ (1 / 2) (ha0.trans_le hb₁.1) h1B.le le_rfl h1gt.le
        have hstep2 := hC (1 / 2) b₂ le_rfl h2C hb₂.2
        unfold Phi
        rw [if_neg (by linarith), if_neg h2C.not_gt, if_neg h1gt.not_ge, if_pos h1B]
        linarith [hBC_mid]
    · unfold Phi
      rw [if_neg (by linarith), if_neg (by linarith), if_neg h1gt.not_ge, if_neg h1C.not_gt]
      exact hC b₁ b₂ h1C hb12 hb₂.2

private lemma Phi_antitone_left {a₁ a₂ b : ℝ} (ha₁ : 0 < a₁) (ha12 : a₁ ≤ a₂)
    (ha₂b : a₂ ≤ b) :
    Phi a₂ b ≤ Phi a₁ b := by
  have ha₂ : 0 < a₂ := ha₁.trans_le ha12
  have hb0 : 0 < b := ha₂.trans_le ha₂b
  rcases le_or_gt (a₁ + b) (1 / 2) with h1A | h1gt
  · rw [show Phi a₁ b = 2 by unfold Phi; rw [if_pos h1A]]
    exact Phi_le_two ha₂ ha₂b
  · rcases lt_or_ge b (1 / 2) with hbB | hbC
    · unfold Phi
      rw [if_neg (by linarith), if_pos hbB, if_neg h1gt.not_ge, if_pos hbB]
      rw [sub_le_sub_iff_left, div_le_div_iff₀ (mul_pos ha₁ hb0) (mul_pos ha₂ hb0)]
      have hfac :
          2 * (a₂ + b - 1 / 2) ^ 2 * (a₁ * b) - 2 * (a₁ + b - 1 / 2) ^ 2 * (a₂ * b) =
            2 * b * (a₂ - a₁) * (a₁ * a₂ - (b - 1 / 2) ^ 2) := by ring
      have hpos : 0 ≤ a₁ * a₂ - (b - 1 / 2) ^ 2 := by
        have h1 : 1 / 2 - b ≤ a₁ := by linarith
        have h2 : 1 / 2 - b ≤ a₂ := by linarith
        have h3 : 0 ≤ 1 / 2 - b := by linarith
        nlinarith
      have : 0 ≤ 2 * b * (a₂ - a₁) * (a₁ * a₂ - (b - 1 / 2) ^ 2) :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha12)) hpos
      linarith
    · unfold Phi
      rw [if_neg (by linarith), if_neg hbC.not_gt, if_neg h1gt.not_ge, if_neg hbC.not_gt]
      exact div_le_div_of_nonneg_right (by linarith) hb0.le

private noncomputable def Gfn (a : ℝ) : ℝ :=
  if a ≤ 0 then 2 * Real.log 2
  else if a ≥ 1 / 2 then 0
  else ∫ b in a..(1 - a), Phi a b

private lemma Gfn_eq_explicit_lo {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 4) :
    Gfn a = (1 - 4 * a) + ((1 - a) + (1 - 2 * a) ^ 2 / (2 * a) * Real.log (1 - 2 * a)) +
      (2 * (1 - a) * Real.log (2 * (1 - a)) - (1 - 2 * a)) := by
  have ha_lt : a < 1 / 2 := by linarith
  unfold Gfn
  rw [if_neg ha0.not_ge, if_neg ha_lt.not_ge]
  have hint_all : IntervalIntegrable (Phi a) volume a (1 - a) := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact Phi_antitone_right ha0 ha_lt.le
  have hiA : IntervalIntegrable (Phi a) volume a (1 / 2 - a) :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hiBC : IntervalIntegrable (Phi a) volume (1 / 2 - a) (1 - a) :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
  have hiB : IntervalIntegrable (Phi a) volume (1 / 2 - a) (1 / 2) :=
    hiBC.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hiC : IntervalIntegrable (Phi a) volume (1 / 2) (1 - a) :=
    hiBC.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hiA hiBC,
    ← intervalIntegral.integral_add_adjacent_intervals hiB hiC, ← add_assoc]
  -- Piece A: [a, 1/2 - a]
  have hA : ∫ b in a..(1 / 2 - a), Phi a b = 1 - 4 * a := by
    have hcongr : ∫ b in a..(1 / 2 - a), Phi a b = ∫ _b in a..(1 / 2 - a), (2 : ℝ) := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [Set.uIcc_of_le (by linarith)] at hb
      unfold Phi
      rw [if_pos (by linarith [hb.2])]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- Piece B: [1/2 - a, 1/2]
  have hB : ∫ b in (1 / 2 - a)..(1 / 2), Phi a b =
      (1 - a) + (1 - 2 * a) ^ 2 / (2 * a) * Real.log (1 - 2 * a) := by
    let fB : ℝ → ℝ := fun b => 2 - 2 * (a + b - 1 / 2) ^ 2 / (a * b)
    have hcongr : ∫ b in (1 / 2 - a)..(1 / 2), Phi a b = ∫ b in (1 / 2 - a)..(1 / 2), fB b := by
      refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun b hb => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hb
      unfold Phi fB
      have hgt : ¬ a + b ≤ 1 / 2 := by linarith [hb.1]
      rw [if_neg hgt]
      rcases lt_or_eq_of_le hb.2 with hlt | rfl
      · rw [if_pos hlt]
      · rw [if_neg (lt_irrefl _)]
        field_simp [ha0.ne']; ring
    rw [hcongr]
    let c := 1 / 2 - a
    let FB : ℝ → ℝ := fun b =>
      2 * b - (2 / a) * (b ^ 2 / 2 - 2 * c * b + c ^ 2 * Real.log b)
    have hderiv : ∀ b ∈ Set.uIcc (1 / 2 - a) (1 / 2), HasDerivAt FB (fB b) b := by
      intro b hb
      rw [Set.uIcc_of_le (by linarith)] at hb
      have hb0 : b ≠ 0 := by linarith [hb.1]
      have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 b := by
        simpa using (hasDerivAt_id' b).const_mul 2
      have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) b b := by
        have h := (hasDerivAt_pow 2 b).div_const 2
        rw [show ((2 : ℕ) : ℝ) * b ^ (2 - 1) / 2 = b by norm_num] at h
        exact h
      have hd3 : HasDerivAt (fun x : ℝ => 2 * c * x) (2 * c) b := by
        simpa using (hasDerivAt_id' b).const_mul (2 * c)
      have hd4 : HasDerivAt (fun x : ℝ => c ^ 2 * Real.log x) (c ^ 2 * b⁻¹) b :=
        (Real.hasDerivAt_log hb0).const_mul (c ^ 2)
      have hcomb := hd1.sub (((hd2.sub hd3).add hd4).const_mul (2 / a))
      have heq : 2 - 2 / a * (b - 2 * c + c ^ 2 * b⁻¹) = fB b := by
        dsimp only [fB, c]
        field_simp [ha0.ne', hb0]
        ring
      exact heq ▸ hcomb
    have hcont : ContinuousOn fB (Set.uIcc (1 / 2 - a) (1 / 2)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine continuousOn_const.sub (ContinuousOn.div ?_ ?_ fun b hb => ?_)
      · fun_prop
      · fun_prop
      · exact (mul_pos ha0 (by linarith [hb.1])).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hlog_eq : Real.log (1 / 2 - a) = Real.log (1 - 2 * a) + Real.log (1 / 2) := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      congr 1; ring
    dsimp only [FB, c]
    rw [hlog_eq]
    field_simp [ha0.ne']
    ring
  -- Piece C: [1/2, 1 - a]
  have hC : ∫ b in (1 / 2)..(1 - a), Phi a b =
      2 * (1 - a) * Real.log (2 * (1 - a)) - (1 - 2 * a) := by
    let fC : ℝ → ℝ := fun b => 2 * (1 - a - b) / b
    have hcongr : ∫ b in (1 / 2)..(1 - a), Phi a b = ∫ b in (1 / 2)..(1 - a), fC b := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [Set.uIcc_of_le (by linarith)] at hb
      unfold Phi fC
      rw [if_neg (by linarith [hb.1]), if_neg (by linarith [hb.1])]
    rw [hcongr]
    let FC : ℝ → ℝ := fun b => 2 * (1 - a) * Real.log b - 2 * b
    have hderiv : ∀ b ∈ Set.uIcc (1 / 2) (1 - a), HasDerivAt FC (fC b) b := by
      intro b hb
      rw [Set.uIcc_of_le (by linarith)] at hb
      have hb0 : b ≠ 0 := by linarith [hb.1]
      have hd := ((Real.hasDerivAt_log hb0).const_mul (2 * (1 - a))).sub
        (by simpa using (hasDerivAt_id' b).const_mul 2)
      have heq : 2 * (1 - a) * b⁻¹ - 2 = fC b := by
        dsimp only [fC]
        field_simp [hb0]
      exact heq ▸ hd
    have hcont : ContinuousOn fC (Set.uIcc (1 / 2) (1 - a)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine ContinuousOn.div ?_ continuousOn_id fun b hb => by linarith [hb.1]
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [FC]
    have hlog2 : Real.log (1 - a) - Real.log (1 / 2 : ℝ) = Real.log (2 * (1 - a)) := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      congr 1; ring
    linarith [show 2 * (1 - a) * Real.log (1 - a) - 2 * (1 - a) -
      (2 * (1 - a) * Real.log (1 / 2 : ℝ) - 2 * (1 / 2 : ℝ)) =
      2 * (1 - a) * (Real.log (1 - a) - Real.log (1 / 2 : ℝ)) - (1 - 2 * a) by ring,
      congrArg (fun t => 2 * (1 - a) * t - (1 - 2 * a)) hlog2]
  rw [hA, hB, hC]

private lemma Gfn_eq_explicit_hi {a : ℝ} (ha : 1 / 4 ≤ a) (ha_lt : a < 1 / 2) :
    Gfn a = (3 / (4 * a) - 3 + 3 * a - (1 - 2 * a) ^ 2 / (2 * a) * Real.log (1 / (2 * a))) +
      (2 * (1 - a) * Real.log (2 * (1 - a)) - (1 - 2 * a)) := by
  have ha0 : 0 < a := by linarith
  unfold Gfn
  rw [if_neg ha0.not_ge, if_neg ha_lt.not_ge]
  have hint_all : IntervalIntegrable (Phi a) volume a (1 - a) := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact Phi_antitone_right ha0 ha_lt.le
  have hiB : IntervalIntegrable (Phi a) volume a (1 / 2) :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hiC : IntervalIntegrable (Phi a) volume (1 / 2) (1 - a) :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hiB hiC]
  -- Piece B: [a, 1/2]
  have hB : ∫ b in a..(1 / 2), Phi a b =
      3 / (4 * a) - 3 + 3 * a - (1 - 2 * a) ^ 2 / (2 * a) * Real.log (1 / (2 * a)) := by
    let fB : ℝ → ℝ := fun b => 2 - 2 * (a + b - 1 / 2) ^ 2 / (a * b)
    have hcongr : ∫ b in a..(1 / 2), Phi a b = ∫ b in a..(1 / 2), fB b := by
      refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun b hb => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hb
      unfold Phi fB
      have hgt : ¬ a + b ≤ 1 / 2 := by linarith [hb.1]
      rw [if_neg hgt]
      rcases lt_or_eq_of_le hb.2 with hlt | rfl
      · rw [if_pos hlt]
      · rw [if_neg (lt_irrefl _)]
        field_simp [ha0.ne']; ring
    rw [hcongr]
    let c := 1 / 2 - a
    let FB : ℝ → ℝ := fun b =>
      2 * b - (2 / a) * (b ^ 2 / 2 - 2 * c * b + c ^ 2 * Real.log b)
    have hderiv : ∀ b ∈ Set.uIcc a (1 / 2), HasDerivAt FB (fB b) b := by
      intro b hb
      rw [Set.uIcc_of_le (by linarith)] at hb
      have hb0 : b ≠ 0 := by linarith [hb.1]
      have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 b := by
        simpa using (hasDerivAt_id' b).const_mul 2
      have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) b b := by
        have h := (hasDerivAt_pow 2 b).div_const 2
        rw [show ((2 : ℕ) : ℝ) * b ^ (2 - 1) / 2 = b by norm_num] at h
        exact h
      have hd3 : HasDerivAt (fun x : ℝ => 2 * c * x) (2 * c) b := by
        simpa using (hasDerivAt_id' b).const_mul (2 * c)
      have hd4 : HasDerivAt (fun x : ℝ => c ^ 2 * Real.log x) (c ^ 2 * b⁻¹) b :=
        (Real.hasDerivAt_log hb0).const_mul (c ^ 2)
      have hcomb := hd1.sub (((hd2.sub hd3).add hd4).const_mul (2 / a))
      have heq : 2 - 2 / a * (b - 2 * c + c ^ 2 * b⁻¹) = fB b := by
        dsimp only [fB, c]
        field_simp [ha0.ne', hb0]
        ring
      exact heq ▸ hcomb
    have hcont : ContinuousOn fB (Set.uIcc a (1 / 2)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine continuousOn_const.sub (ContinuousOn.div ?_ ?_ fun b hb => ?_)
      · fun_prop
      · fun_prop
      · exact (mul_pos ha0 (by linarith [hb.1])).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hlog_eq : Real.log (1 / 2 : ℝ) - Real.log a = Real.log (1 / (2 * a)) := by
      rw [← Real.log_div (by norm_num) ha0.ne']
      congr 1; ring
    dsimp only [FB, c]
    have hrearr :
        2 * (1 / 2 : ℝ) - 2 / a * ((1 / 2) ^ 2 / 2 - 2 * (1 / 2 - a) * (1 / 2) +
            (1 / 2 - a) ^ 2 * Real.log (1 / 2)) -
          (2 * a - 2 / a * (a ^ 2 / 2 - 2 * (1 / 2 - a) * a + (1 / 2 - a) ^ 2 * Real.log a)) =
        3 / (4 * a) - 3 + 3 * a - (1 - 2 * a) ^ 2 / (2 * a) * (Real.log (1 / 2 : ℝ) - Real.log a) := by
      field_simp [ha0.ne']; ring
    rw [hrearr, hlog_eq]
  -- Piece C: [1/2, 1 - a]
  have hC : ∫ b in (1 / 2)..(1 - a), Phi a b =
      2 * (1 - a) * Real.log (2 * (1 - a)) - (1 - 2 * a) := by
    let fC : ℝ → ℝ := fun b => 2 * (1 - a - b) / b
    have hcongr : ∫ b in (1 / 2)..(1 - a), Phi a b = ∫ b in (1 / 2)..(1 - a), fC b := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [Set.uIcc_of_le (by linarith)] at hb
      unfold Phi fC
      rw [if_neg (by linarith [hb.1]), if_neg (by linarith [hb.1])]
    rw [hcongr]
    let FC : ℝ → ℝ := fun b => 2 * (1 - a) * Real.log b - 2 * b
    have hderiv : ∀ b ∈ Set.uIcc (1 / 2) (1 - a), HasDerivAt FC (fC b) b := by
      intro b hb
      rw [Set.uIcc_of_le (by linarith)] at hb
      have hb0 : b ≠ 0 := by linarith [hb.1]
      have hd := ((Real.hasDerivAt_log hb0).const_mul (2 * (1 - a))).sub
        (by simpa using (hasDerivAt_id' b).const_mul 2)
      have heq : 2 * (1 - a) * b⁻¹ - 2 = fC b := by
        dsimp only [fC]
        field_simp [hb0]
      exact heq ▸ hd
    have hcont : ContinuousOn fC (Set.uIcc (1 / 2) (1 - a)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine ContinuousOn.div ?_ continuousOn_id fun b hb => by linarith [hb.1]
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [FC]
    have hlog2 : Real.log (1 - a) - Real.log (1 / 2 : ℝ) = Real.log (2 * (1 - a)) := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      congr 1; ring
    linarith [show 2 * (1 - a) * Real.log (1 - a) - 2 * (1 - a) -
      (2 * (1 - a) * Real.log (1 / 2 : ℝ) - 2 * (1 / 2 : ℝ)) =
      2 * (1 - a) * (Real.log (1 - a) - Real.log (1 / 2 : ℝ)) - (1 - 2 * a) by ring,
      congrArg (fun t => 2 * (1 - a) * t - (1 - 2 * a)) hlog2]
  rw [hB, hC]

private lemma Gfn_nonneg {a : ℝ} : 0 ≤ Gfn a := by
  unfold Gfn
  split_ifs with h1 h2
  · positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · exact le_rfl
  · refine intervalIntegral.integral_nonneg (by linarith) fun b hb => ?_
    exact Phi_nonneg (not_le.mp h1) hb.1 (by linarith [hb.2])

private lemma Gfn_le_two_log_two {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2) :
    Gfn a ≤ 2 * Real.log 2 := by
  -- For any a ∈ (0, 1/2), Phi a b ≤ 2 on [a, 1/2] and Phi a b ≤ 2*(1-b)/b on [1/2, 1-a]
  unfold Gfn
  rw [if_neg ha0.not_ge, if_neg ha.not_ge]
  have hint_all : IntervalIntegrable (Phi a) volume a (1 - a) := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact Phi_antitone_right ha0 ha.le
  have hi1 : IntervalIntegrable (Phi a) volume a (1 / 2) :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hi2 : IntervalIntegrable (Phi a) volume (1 / 2) (1 - a) :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h1 : ∫ b in a..(1 / 2), Phi a b ≤ 1 := by
    calc
      ∫ b in a..(1 / 2), Phi a b ≤ ∫ _b in a..(1 / 2), (2 : ℝ) :=
        intervalIntegral.integral_mono_on ha.le hi1 intervalIntegrable_const fun b hb =>
          Phi_le_two ha0 hb.1
      _ = 2 * (1 / 2 - a) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 1 := by linarith
  have h2 : ∫ b in (1 / 2)..(1 - a), Phi a b ≤ 2 * Real.log 2 - 1 := by
    let g : ℝ → ℝ := fun b => 2 * (1 - b) / b
    have hcont : ContinuousOn g (Set.uIcc (1 / 2) 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      refine ContinuousOn.div ?_ continuousOn_id fun b hb => by linarith [hb.1]
      fun_prop
    have hig : IntervalIntegrable g volume (1 / 2) (1 - a) :=
      hcont.intervalIntegrable.mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by linarith))
    have hle1 : ∫ b in (1 / 2)..(1 - a), Phi a b ≤ ∫ b in (1 / 2)..(1 - a), g b := by
      refine intervalIntegral.integral_mono_on (by linarith) hi2 hig fun b hb => ?_
      unfold Phi g
      rw [if_neg (by linarith [hb.1]), if_neg (by linarith [hb.1])]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith [hb.1])
    have hle2 : ∫ b in (1 / 2)..(1 - a), g b ≤ ∫ b in (1 / 2)..1, g b := by
      have hi_tail : IntervalIntegrable g volume (1 - a) 1 :=
        hcont.intervalIntegrable.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc (by linarith) le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals hig hi_tail]
      have hnn : 0 ≤ ∫ b in (1 - a)..1, g b :=
        intervalIntegral.integral_nonneg (by linarith) fun b hb =>
          div_nonneg (by linarith [hb.2]) (by linarith [hb.1])
      linarith
    have heval : ∫ b in (1 / 2)..1, g b = 2 * Real.log 2 - 1 := by
      let FG : ℝ → ℝ := fun b => 2 * Real.log b - 2 * b
      have hderiv : ∀ b ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt FG (g b) b := by
        intro b hb
        rw [Set.uIcc_of_le (by norm_num)] at hb
        have hb0 : b ≠ 0 := by linarith [hb.1]
        have hd := ((Real.hasDerivAt_log hb0).const_mul 2).sub
          (by simpa using (hasDerivAt_id' b).const_mul 2)
        have heq : 2 * b⁻¹ - 2 = g b := by
          dsimp only [g]
          field_simp [hb0]
        exact heq ▸ hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp only [FG]
      rw [Real.log_one, show Real.log (1 / 2 : ℝ) = -Real.log 2 by
        rw [one_div, Real.log_inv]]
      ring
    linarith
  linarith

private lemma Gfn_antitoneOn : AntitoneOn Gfn (Set.Icc 0 (1 / 2)) := by
  intro a₁ ha₁ a₂ ha₂ ha12
  rcases eq_or_lt_of_le ha₁.1 with rfl | ha₁_pos
  · rcases eq_or_lt_of_le ha₂.1 with rfl | ha₂_pos
    · exact le_rfl
    · rcases eq_or_lt_of_le ha₂.2 with rfl | ha₂_lt
      · unfold Gfn
        rw [if_pos le_rfl, if_neg (by norm_num), if_pos le_rfl]
        positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      · rw [show Gfn 0 = 2 * Real.log 2 by unfold Gfn; rw [if_pos le_rfl]]
        exact Gfn_le_two_log_two ha₂_pos ha₂_lt
  · have ha₂_pos : 0 < a₂ := ha₁_pos.trans_le ha12
    rcases eq_or_lt_of_le ha₂.2 with rfl | ha₂_lt
    · rw [show Gfn (1 / 2) = 0 by unfold Gfn; rw [if_neg (by norm_num), if_pos le_rfl]]
      exact Gfn_nonneg
    · have ha₁_lt : a₁ < 1 / 2 := ha12.trans_lt ha₂_lt
      unfold Gfn
      rw [if_neg ha₁_pos.not_ge, if_neg ha₁_lt.not_ge,
        if_neg ha₂_pos.not_ge, if_neg ha₂_lt.not_ge]
      have hi1 : IntervalIntegrable (Phi a₁) volume a₁ (1 - a₁) := by
        apply AntitoneOn.intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)]
        exact Phi_antitone_right ha₁_pos ha₁_lt.le
      have hi2 : IntervalIntegrable (Phi a₂) volume a₂ (1 - a₂) := by
        apply AntitoneOn.intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)]
        exact Phi_antitone_right ha₂_pos ha₂_lt.le
      have hi1_mid : IntervalIntegrable (Phi a₁) volume a₂ (1 - a₂) :=
        hi1.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc ha12 (by linarith))
      have hi1_l : IntervalIntegrable (Phi a₁) volume a₁ a₂ :=
        hi1.mono_set (by
          rw [Set.uIcc_of_le ha12, Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc le_rfl (by linarith))
      have hi1_r : IntervalIntegrable (Phi a₁) volume (1 - a₂) (1 - a₁) :=
        hi1.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc (by linarith) le_rfl)
      have hsplit : ∫ b in a₁..(1 - a₁), Phi a₁ b =
          (∫ b in a₁..a₂, Phi a₁ b) + (∫ b in a₂..(1 - a₂), Phi a₁ b) +
            ∫ b in (1 - a₂)..(1 - a₁), Phi a₁ b := by
        have hi1_lr : IntervalIntegrable (Phi a₁) volume a₁ (1 - a₂) :=
          hi1.mono_set (by
            rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
            exact Set.Icc_subset_Icc le_rfl (by linarith))
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1_lr hi1_r,
          ← intervalIntegral.integral_add_adjacent_intervals hi1_l hi1_mid]
      have hmid : ∫ b in a₂..(1 - a₂), Phi a₂ b ≤ ∫ b in a₂..(1 - a₂), Phi a₁ b :=
        intervalIntegral.integral_mono_on (by linarith) hi2 hi1_mid fun b hb =>
          Phi_antitone_left ha₁_pos ha12 hb.1
      have hnl : 0 ≤ ∫ b in a₁..a₂, Phi a₁ b :=
        intervalIntegral.integral_nonneg ha12 fun b hb =>
          Phi_nonneg ha₁_pos hb.1 (by linarith [hb.2])
      have hnr : 0 ≤ ∫ b in (1 - a₂)..(1 - a₁), Phi a₁ b :=
        intervalIntegral.integral_nonneg (by linarith) fun b hb =>
          Phi_nonneg ha₁_pos (by linarith [hb.1]) (by linarith [hb.2])
      linarith

/- ### Section 4: Explicit Upper Bound on `∫ a in 0..(1/2), Gfn a` -/

private lemma log_one_sub_le_poly4 {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.log (1 - u) ≤ -u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / 4 := by
  let g : ℝ → ℝ := fun x => Real.log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4
  have hg_anti : AntitoneOn g (Set.Icc 0 (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
    · refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_) ?_
      · exact ContinuousOn.log (by fun_prop) fun x hx => by linarith [hx.2]
      · fun_prop
      · fun_prop
      · fun_prop
      · fun_prop
    · intro x hx
      rw [interior_Icc] at hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
          have h0 : (0 : ℝ) - 1 = -1 := by norm_num
          exact h0 ▸ h
        have h := hsub.log h1x
        have heq : (-1 : ℝ) / (1 - x) = -(1 - x)⁻¹ := by ring
        exact heq ▸ h
      have hd : HasDerivAt g (-(1 - x)⁻¹ + 1 + x + x ^ 2 + x ^ 3) x := by
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          have h := (hasDerivAt_pow 2 x).div_const 2
          rw [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x by norm_num] at h
          exact h
        have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
          have h := (hasDerivAt_pow 3 x).div_const 3
          have heq : ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 := by norm_num
          exact heq ▸ h
        have h4 : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (x ^ 3) x := by
          have h := (hasDerivAt_pow 4 x).div_const 4
          have heq : ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 4 = x ^ 3 := by norm_num
          exact heq ▸ h
        exact (((hd1.add (hasDerivAt_id' x)).add h2).add h3).add h4
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
          have h0 : (0 : ℝ) - 1 = -1 := by norm_num
          exact h0 ▸ h
        have h := hsub.log h1x.ne'
        have heq : (-1 : ℝ) / (1 - x) = -(1 - x)⁻¹ := by ring
        exact heq ▸ h
      have hd : HasDerivAt g (-(1 - x)⁻¹ + 1 + x + x ^ 2 + x ^ 3) x := by
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          have h := (hasDerivAt_pow 2 x).div_const 2
          rw [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x by norm_num] at h
          exact h
        have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
          have h := (hasDerivAt_pow 3 x).div_const 3
          have heq : ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 := by norm_num
          exact heq ▸ h
        have h4 : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (x ^ 3) x := by
          have h := (hasDerivAt_pow 4 x).div_const 4
          have heq : ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 4 = x ^ 3 := by norm_num
          exact heq ▸ h
        exact (((hd1.add (hasDerivAt_id' x)).add h2).add h3).add h4
      rw [hd.deriv]
      have hsimp : -(1 - x)⁻¹ + 1 + x + x ^ 2 + x ^ 3 = -(x ^ 4 / (1 - x)) := by
        field_simp [h1x.ne']; ring
      rw [hsimp]
      exact neg_nonpos.mpr (div_nonneg (by positivity) h1x.le)
  have hle := hg_anti ⟨le_rfl, by norm_num⟩ ⟨hu0, hu⟩ hu0
  have hg0 : g 0 = 0 := by simp [g]
  dsimp only [g] at hle hg0
  linarith

private lemma integral_regC :
    ∫ a in (0 : ℝ)..(1 / 2), (2 * (1 - a) * Real.log (2 * (1 - a)) - (1 - 2 * a)) =
      Real.log 2 - 5 / 8 := by
  let f : ℝ → ℝ := fun a => 2 * (1 - a) * Real.log (2 * (1 - a)) - (1 - 2 * a)
  let F : ℝ → ℝ := fun a =>
    -(1 - a) ^ 2 * Real.log (2 * (1 - a)) + (1 - a) ^ 2 / 2 - a + a ^ 2
  have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt F (f a) a := by
    intro a ha
    rw [Set.uIcc_of_le (by norm_num)] at ha
    have h1a : 0 < 1 - a := by linarith [ha.2]
    have h2a : 2 * (1 - a) ≠ 0 := by linarith
    have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) a := by
      have h := (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id' a)
      have h0 : (0 : ℝ) - 1 = -1 := by norm_num
      exact h0 ▸ h
    have hd_sq : HasDerivAt (fun t : ℝ => -(1 - t) ^ 2) (2 * (1 - a)) a := by
      have h := (hd_sub.pow 2).neg
      have heq : -(((2 : ℕ) : ℝ) * (1 - a) ^ (2 - 1) * (-1)) = 2 * (1 - a) := by norm_num
      exact heq ▸ h
    have hd_log : HasDerivAt (fun t : ℝ => Real.log (2 * (1 - t))) (-(1 - a)⁻¹) a := by
      have h := (hd_sub.const_mul 2).log h2a
      have heq : 2 * (-1 : ℝ) / (2 * (1 - a)) = -(1 - a)⁻¹ := by
        field_simp [h1a.ne']
      exact heq ▸ h
    have hd_prod := hd_sq.mul hd_log
    have hd_sq2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 / 2) (-(1 - a)) a := by
      have h := (hd_sub.pow 2).div_const 2
      have heq : ((2 : ℕ) : ℝ) * (1 - a) ^ (2 - 1) * (-1) / 2 = -(1 - a) := by norm_num; ring
      exact heq ▸ h
    have hd_lin : HasDerivAt (fun t : ℝ => t) 1 a := hasDerivAt_id' a
    have hd_a2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a) a := by
      simpa using hasDerivAt_pow 2 a
    have hcomb := ((hd_prod.add hd_sq2).sub hd_lin).add hd_a2
    have heq :
        2 * (1 - a) * Real.log (2 * (1 - a)) + -(1 - a) ^ 2 * -(1 - a)⁻¹ + -(1 - a) - 1 + 2 * a =
        f a := by
      dsimp only [f]
      field_simp [h1a.ne']
      ring
    exact heq ▸ hcomb
  have hcont : ContinuousOn f (Set.uIcc (0 : ℝ) (1 / 2)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine ContinuousOn.sub (ContinuousOn.mul ?_ ?_) ?_
    · fun_prop
    · exact ContinuousOn.log (by fun_prop) fun a ha => by linarith [ha.2]
    · fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  norm_num [Real.log_one]
  ring

private lemma integral_Gfn_le :
    ∫ a in (0 : ℝ)..(1 / 2), Gfn a ≤ 373 / 1280 - 1 / 2 + 17 / 24 * Real.log 2 := by
  have hint_all : IntervalIntegrable Gfn volume 0 (1 / 2) := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    exact Gfn_antitoneOn
  have hi_lo : IntervalIntegrable Gfn volume 0 (1 / 4) :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc le_rfl (by norm_num))
  have hi_hi : IntervalIntegrable Gfn volume (1 / 4) (1 / 2) :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_lo hi_hi]
  let regC : ℝ → ℝ := fun a => 2 * (1 - a) * Real.log (2 * (1 - a)) - (1 - 2 * a)
  have hcontC : ContinuousOn regC (Set.uIcc (0 : ℝ) (1 / 2)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine ContinuousOn.sub (ContinuousOn.mul ?_ ?_) ?_
    · fun_prop
    · exact ContinuousOn.log (by fun_prop) fun a ha => by linarith [ha.2]
    · fun_prop
  have hiC_lo : IntervalIntegrable regC volume 0 (1 / 4) :=
    hcontC.intervalIntegrable.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc le_rfl (by norm_num))
  have hiC_hi : IntervalIntegrable regC volume (1 / 4) (1 / 2) :=
    hcontC.intervalIntegrable.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  -- Piece 1: [0, 1/4]
  let Plo : ℝ → ℝ := fun a =>
    1 - 2 * a - 4 / 3 * a ^ 2 - 2 / 3 * a ^ 3 + 8 / 3 * a ^ 4 - 8 * a ^ 5
  have hcont_lo : ContinuousOn Plo (Set.uIcc (0 : ℝ) (1 / 4)) := by fun_prop
  have hle_lo : ∫ a in (0 : ℝ)..(1 / 4), Gfn a ≤
      (∫ a in (0 : ℝ)..(1 / 4), Plo a) + ∫ a in (0 : ℝ)..(1 / 4), regC a := by
    rw [← intervalIntegral.integral_add hcont_lo.intervalIntegrable hiC_lo]
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hi_lo
      (hcont_lo.intervalIntegrable.add hiC_lo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by
        show volume ({a : ℝ | ¬ a ≠ 0}) = 0
        simp))] with a ha hne
    have ha0 : 0 < a := lt_of_le_of_ne ha.1 hne.symm
    have ha4 : a ≤ 1 / 4 := ha.2
    rw [Gfn_eq_explicit_lo ha0 ha4]
    have hlog := log_one_sub_le_poly4 (u := 2 * a) (by linarith) (by linarith)
    have hcoeff : 0 ≤ (1 - 2 * a) ^ 2 / (2 * a) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog hcoeff
    have halg :
        (1 - 4 * a) + ((1 - a) + (1 - 2 * a) ^ 2 / (2 * a) *
          (-(2 * a) - (2 * a) ^ 2 / 2 - (2 * a) ^ 3 / 3 - (2 * a) ^ 4 / 4)) = Plo a := by
      dsimp only [Plo]
      field_simp [ha0.ne']
      ring
    linarith
  have hint_lo : ∫ a in (0 : ℝ)..(1 / 4), Plo a = 8299 / 46080 := by
    let Flo : ℝ → ℝ := fun a =>
      a - a ^ 2 - 4 / 9 * a ^ 3 - 1 / 6 * a ^ 4 + 8 / 15 * a ^ 5 - 4 / 3 * a ^ 6
    have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) (1 / 4), HasDerivAt Flo (Plo a) a := by
      intro a _
      have hd1 := hasDerivAt_id' a
      have hd2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
      have hd3 : HasDerivAt (fun t : ℝ => 4 / 9 * t ^ 3) (4 / 3 * a ^ 2) a := by
        have h := (hasDerivAt_pow 3 a).const_mul (4 / 9 : ℝ)
        have heq : (4 / 9 : ℝ) * (((3 : ℕ) : ℝ) * a ^ (3 - 1)) = 4 / 3 * a ^ 2 := by norm_num; ring
        exact heq ▸ h
      have hd4 : HasDerivAt (fun t : ℝ => 1 / 6 * t ^ 4) (2 / 3 * a ^ 3) a := by
        have h := (hasDerivAt_pow 4 a).const_mul (1 / 6 : ℝ)
        have heq : (1 / 6 : ℝ) * (((4 : ℕ) : ℝ) * a ^ (4 - 1)) = 2 / 3 * a ^ 3 := by norm_num; ring
        exact heq ▸ h
      have hd5 : HasDerivAt (fun t : ℝ => 8 / 15 * t ^ 5) (8 / 3 * a ^ 4) a := by
        have h := (hasDerivAt_pow 5 a).const_mul (8 / 15 : ℝ)
        have heq : (8 / 15 : ℝ) * (((5 : ℕ) : ℝ) * a ^ (5 - 1)) = 8 / 3 * a ^ 4 := by norm_num; ring
        exact heq ▸ h
      have hd6 : HasDerivAt (fun t : ℝ => 4 / 3 * t ^ 6) (8 * a ^ 5) a := by
        have h := (hasDerivAt_pow 6 a).const_mul (4 / 3 : ℝ)
        have heq : (4 / 3 : ℝ) * (((6 : ℕ) : ℝ) * a ^ (6 - 1)) = 8 * a ^ 5 := by norm_num; ring
        exact heq ▸ h
      exact ((((hd1.sub hd2).sub hd3).sub hd4).add hd5).sub hd6
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_lo.intervalIntegrable]
    dsimp only [Flo]
    norm_num
  -- Piece 2: [1/4, 1/2]
  let Phi_ub : ℝ → ℝ := fun a =>
    (-7 / 24) / a + 31 / 6 - 139 / 6 * a + 136 / 3 * a ^ 2 - 142 / 3 * a ^ 3 +
      88 / 3 * a ^ 4 - 8 * a ^ 5
  have hcont_hi : ContinuousOn Phi_ub (Set.uIcc (1 / 4 : ℝ) (1 / 2)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.sub (ContinuousOn.add
      (ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact ContinuousOn.div continuousOn_const continuousOn_id fun a ha => by linarith [ha.1]
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
  have hle_hi : ∫ a in (1 / 4 : ℝ)..(1 / 2), Gfn a ≤
      (∫ a in (1 / 4 : ℝ)..(1 / 2), Phi_ub a) + ∫ a in (1 / 4 : ℝ)..(1 / 2), regC a := by
    rw [← intervalIntegral.integral_add hcont_hi.intervalIntegrable hiC_hi]
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hi_hi
      (hcont_hi.intervalIntegrable.add hiC_hi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by
        show volume ({a : ℝ | ¬ a ≠ 1 / 2}) = 0
        simp))] with a ha hne
    have ha4 : 1 / 4 ≤ a := ha.1
    have ha_lt : a < 1 / 2 := lt_of_le_of_ne ha.2 hne
    have ha0 : 0 < a := by linarith
    rw [Gfn_eq_explicit_hi ha4 ha_lt]
    have hlog := log_one_sub_le_poly4 (u := 1 - 2 * a) (by linarith) (by linarith)
    have hlog_inv : (1 - 2 * a) + (1 - 2 * a) ^ 2 / 2 + (1 - 2 * a) ^ 3 / 3 +
        (1 - 2 * a) ^ 4 / 4 ≤ Real.log (1 / (2 * a)) := by
      have h1 : Real.log (1 / (2 * a)) = -Real.log (1 - (1 - 2 * a)) := by
        rw [show 1 - (1 - 2 * a) = 2 * a by ring, one_div, Real.log_inv]
      linarith
    have hcoeff : 0 ≤ (1 - 2 * a) ^ 2 / (2 * a) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog_inv hcoeff
    have halg :
        3 / (4 * a) - 3 + 3 * a - (1 - 2 * a) ^ 2 / (2 * a) *
          ((1 - 2 * a) + (1 - 2 * a) ^ 2 / 2 + (1 - 2 * a) ^ 3 / 3 + (1 - 2 * a) ^ 4 / 4) =
        Phi_ub a := by
      dsimp only [Phi_ub]
      field_simp [ha0.ne']
      ring
    linarith
  have hint_hi : ∫ a in (1 / 4 : ℝ)..(1 / 2), Phi_ub a =
      10889 / 46080 - 7 / 24 * Real.log 2 := by
    let Fhi : ℝ → ℝ := fun a =>
      (-7 / 24) * Real.log a + 31 / 6 * a - 139 / 12 * a ^ 2 + 136 / 9 * a ^ 3 -
        71 / 6 * a ^ 4 + 88 / 15 * a ^ 5 - 4 / 3 * a ^ 6
    have hderiv : ∀ a ∈ Set.uIcc (1 / 4 : ℝ) (1 / 2), HasDerivAt Fhi (Phi_ub a) a := by
      intro a ha
      rw [Set.uIcc_of_le (by norm_num)] at ha
      have ha0 : a ≠ 0 := by linarith [ha.1]
      have hd0 : HasDerivAt (fun t : ℝ => (-7 / 24) * Real.log t) ((-7 / 24) / a) a := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ha0).const_mul (-7 / 24 : ℝ)
      have hd1 : HasDerivAt (fun t : ℝ => 31 / 6 * t) (31 / 6) a := by
        simpa using (hasDerivAt_id' a).const_mul (31 / 6 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ => 139 / 12 * t ^ 2) (139 / 6 * a) a := by
        have h := (hasDerivAt_pow 2 a).const_mul (139 / 12 : ℝ)
        have heq : (139 / 12 : ℝ) * (((2 : ℕ) : ℝ) * a ^ (2 - 1)) = 139 / 6 * a := by norm_num; ring
        exact heq ▸ h
      have hd3 : HasDerivAt (fun t : ℝ => 136 / 9 * t ^ 3) (136 / 3 * a ^ 2) a := by
        have h := (hasDerivAt_pow 3 a).const_mul (136 / 9 : ℝ)
        have heq : (136 / 9 : ℝ) * (((3 : ℕ) : ℝ) * a ^ (3 - 1)) = 136 / 3 * a ^ 2 := by norm_num; ring
        exact heq ▸ h
      have hd4 : HasDerivAt (fun t : ℝ => 71 / 6 * t ^ 4) (142 / 3 * a ^ 3) a := by
        have h := (hasDerivAt_pow 4 a).const_mul (71 / 6 : ℝ)
        have heq : (71 / 6 : ℝ) * (((4 : ℕ) : ℝ) * a ^ (4 - 1)) = 142 / 3 * a ^ 3 := by norm_num; ring
        exact heq ▸ h
      have hd5 : HasDerivAt (fun t : ℝ => 88 / 15 * t ^ 5) (88 / 3 * a ^ 4) a := by
        have h := (hasDerivAt_pow 5 a).const_mul (88 / 15 : ℝ)
        have heq : (88 / 15 : ℝ) * (((5 : ℕ) : ℝ) * a ^ (5 - 1)) = 88 / 3 * a ^ 4 := by norm_num; ring
        exact heq ▸ h
      have hd6 : HasDerivAt (fun t : ℝ => 4 / 3 * t ^ 6) (8 * a ^ 5) a := by
        have h := (hasDerivAt_pow 6 a).const_mul (4 / 3 : ℝ)
        have heq : (4 / 3 : ℝ) * (((6 : ℕ) : ℝ) * a ^ (6 - 1)) = 8 * a ^ 5 := by norm_num; ring
        exact heq ▸ h
      exact (((((hd0.add hd1).sub hd2).add hd3).sub hd4).add hd5).sub hd6
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_hi.intervalIntegrable]
    dsimp only [Fhi]
    have hlog2 : Real.log (1 / 2 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      congr 1; norm_num
    linarith [show (-7 / 24 : ℝ) * Real.log (1 / 2) - (-7 / 24) * Real.log (1 / 4) =
      -7 / 24 * (Real.log (1 / 2) - Real.log (1 / 4)) by ring,
      congrArg (fun t => (-7 / 24 : ℝ) * t) hlog2]
  have hC_sum : (∫ a in (0 : ℝ)..(1 / 4), regC a) + ∫ a in (1 / 4 : ℝ)..(1 / 2), regC a =
      Real.log 2 - 5 / 8 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hiC_lo hiC_hi]
    exact integral_regC
  linarith [hle_lo, hle_hi, hint_lo, hint_hi, hC_sum]

/- ### Section 5: Structural Characterization of `T 1` and `T 2` and Final Assembly -/

private lemma prime_of_mem_T1 {m : ℕ} (hm0 : m ≠ 0) (hlen : m.primeFactorsList.length = 1) :
    m.Prime := by
  have hprod := Nat.prod_primeFactorsList hm0
  cases h : m.primeFactorsList with
  | nil => simp [h] at hlen
  | cons p l =>
    cases l with
    | nil =>
      rw [h, List.prod_singleton] at hprod
      have hmem : p ∈ m.primeFactorsList := by rw [h]; simp
      rw [← hprod]
      exact Nat.prime_of_mem_primeFactorsList hmem
    | cons _ _ => simp [h] at hlen

private lemma semiprime_of_mem_T2 {m : ℕ} (hsq : Squarefree m)
    (hlen : m.primeFactorsList.length = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p * q := by
  have hprod := Nat.prod_primeFactorsList hsq.ne_zero
  cases h : m.primeFactorsList with
  | nil => simp [h] at hlen
  | cons p l =>
    cases l with
    | nil => simp [h] at hlen
    | cons q l' =>
      cases l' with
      | nil =>
        have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
        have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
        have hm : m = p * q := by
          rw [h] at hprod
          simpa [List.prod_cons, List.prod_nil] using hprod.symm
        have hne : p ≠ q := by
          intro heq
          subst heq
          rw [hm] at hsq
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨1, by ring⟩))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨p, q, hp, hq, hlt, hm⟩
        · exact ⟨q, p, hq, hp, hgt, by rw [hm, mul_comm]⟩
      | cons _ _ => simp [h] at hlen

private lemma bound_W1_aux {x : ℕ} {v : ℝ} (hx3 : 3 ≤ x) (hv : 0 < v)
    (hL12 : 12 ≤ Real.log (x : ℝ))
    (hμ1 : (∑ p ∈ primeSet x 0 1, Real.log (p : ℝ) / (Real.log (x : ℝ) * (p : ℝ))) ≤ 2) :
    let L := Real.log (x : ℝ)
    let T1 := (Icc (1 : ℕ) x).filter fun m : ℕ => Squarefree m ∧ m.primeFactorsList.length = 1 ∧
      (∀ q ∈ m.primeFactors, v ^ 2 * L < Real.log (q : ℝ)) ∧
      v ^ 2 / 2 * L ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ (1 - v ^ 2 / 2) * L
    (∑ m ∈ T1, (Hfn L m + 2 ^ 1 * (4 / L)) / (m : ℝ)) ≤ 1 / 2 + 12 / L + (16 / v ^ 2) / L := by
  intro L T1
  have hLpos : 0 < L := by linarith
  have hsplit : (∑ m ∈ T1, (Hfn L m + 2 ^ 1 * (4 / L)) / (m : ℝ)) =
      (∑ m ∈ T1, Hfn L m / (m : ℝ)) + (8 / L) * ∑ m ∈ T1, 1 / (m : ℝ) := by
    simp_rw [add_div, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hsplit]
  have hT1_sub : T1 ⊆ primeSet x 0 1 := by
    intro m hm
    obtain ⟨hI, _, hlen, _, _, hhi⟩ := mem_filter.mp hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hI).1
    have hpr : m.Prime := prime_of_mem_T1 (by omega) hlen
    refine mem_filter.mpr ⟨hI, hpr, ?_, ?_⟩
    · rw [zero_mul]
      exact Real.log_pos (by exact_mod_cast hpr.one_lt)
    · rw [one_mul]
      exact hhi.trans (by nlinarith)
  have hmain1 : (∑ m ∈ T1, Hfn L m / (m : ℝ)) ≤ 1 / 2 + 12 / L := by
    have hcongr : (∑ m ∈ T1, Hfn L m / (m : ℝ)) =
        ∑ p ∈ T1, (1 - Real.log (p : ℝ) / L) * (Real.log (p : ℝ) / (L * (p : ℝ))) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := mem_filter.mp (hT1_sub hp)
      have hhi : Real.log (p : ℝ) / L ≤ 1 := (div_le_one hLpos).mpr (by simpa using hp'.2.2.2)
      rw [Hfn_prime hLpos hp'.2.1 hhi]
      ring
    rw [hcongr]
    have hsub_le :
        (∑ p ∈ T1, (1 - Real.log (p : ℝ) / L) * (Real.log (p : ℝ) / (L * (p : ℝ)))) ≤
          ∑ p ∈ primeSet x 0 1,
            (1 - Real.log (p : ℝ) / L) * (Real.log (p : ℝ) / (L * (p : ℝ))) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hT1_sub fun p hp _ => ?_
      have hp' := mem_filter.mp hp
      have hhi : Real.log (p : ℝ) / L ≤ 1 := (div_le_one hLpos).mpr (by simpa using hp'.2.2.2)
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.2.1.one_lt.le)
      exact mul_nonneg (sub_nonneg.mpr hhi) (by positivity)
    have hant := sum_antitone_prime_le hx3 le_rfl (by norm_num : (0 : ℝ) ≤ 1) le_rfl
      (φ := fun t => 1 - t) (fun _ _ _ _ h => by linarith) (fun t ht => by linarith [ht.2])
    have hint1 : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - t) t := by
        intro t _
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
          have h := (hasDerivAt_pow 2 t).div_const 2
          rw [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by norm_num] at h
          exact h
        exact (hasDerivAt_id' t).sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      norm_num
    dsimp only at hant
    rw [hint1, sub_zero, mul_one] at hant
    exact hsub_le.trans hant
  have herr1 : (8 / L) * (∑ m ∈ T1, 1 / (m : ℝ)) ≤ (16 / v ^ 2) / L := by
    have hrec : (∑ m ∈ T1, 1 / (m : ℝ)) ≤ 2 / v ^ 2 := by
      have hterm : ∀ m ∈ T1, 1 / (m : ℝ) ≤ (1 / v ^ 2) * (Real.log (m : ℝ) / (L * (m : ℝ))) := by
        intro m hm
        obtain ⟨hI, _, hlen, hmin, _, _⟩ := mem_filter.mp hm
        have hpr : m.Prime := prime_of_mem_T1 (by have := (mem_Icc.mp hI).1; omega) hlen
        have hlog_gt : v ^ 2 * L < Real.log (m : ℝ) :=
          hmin m (Nat.mem_primeFactors.mpr ⟨hpr, dvd_rfl, hpr.ne_zero⟩)
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hpr.pos
        have hv2 : 0 < v ^ 2 := by positivity
        have h1 : 1 ≤ Real.log (m : ℝ) / (v ^ 2 * L) :=
          (one_le_div (mul_pos hv2 hLpos)).mpr hlog_gt.le
        calc
          1 / (m : ℝ) ≤ (Real.log (m : ℝ) / (v ^ 2 * L)) / (m : ℝ) :=
            div_le_div_of_nonneg_right h1 hmpos.le
          _ = (1 / v ^ 2) * (Real.log (m : ℝ) / (L * (m : ℝ))) := by ring
      calc
        (∑ m ∈ T1, 1 / (m : ℝ))
            ≤ ∑ m ∈ T1, (1 / v ^ 2) * (Real.log (m : ℝ) / (L * (m : ℝ))) :=
              Finset.sum_le_sum hterm
        _ = (1 / v ^ 2) * ∑ m ∈ T1, Real.log (m : ℝ) / (L * (m : ℝ)) := by
              rw [← Finset.mul_sum]
        _ ≤ (1 / v ^ 2) * ∑ p ∈ primeSet x 0 1, Real.log (p : ℝ) / (L * (p : ℝ)) := by
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hT1_sub fun p hp _ => ?_) (by positivity)
              have hpr := (mem_filter.mp hp).2.1
              have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
              positivity
        _ ≤ (1 / v ^ 2) * 2 := mul_le_mul_of_nonneg_left hμ1 (by positivity)
        _ = 2 / v ^ 2 := by ring
    calc
      (8 / L) * (∑ m ∈ T1, 1 / (m : ℝ)) ≤ (8 / L) * (2 / v ^ 2) :=
        mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = (16 / v ^ 2) / L := by ring
  linarith

private lemma bound_W2_main_aux {x : ℕ} {v : ℝ} (hx3 : 3 ≤ x) (hv : 0 < v)
    (hL12 : 12 ≤ Real.log (x : ℝ)) :
    let L := Real.log (x : ℝ)
    let T2 := (Icc (1 : ℕ) x).filter fun m : ℕ => Squarefree m ∧ m.primeFactorsList.length = 2 ∧
      (∀ q ∈ m.primeFactors, v ^ 2 * L < Real.log (q : ℝ)) ∧
      v ^ 2 / 2 * L ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ (1 - v ^ 2 / 2) * L
    (∑ m ∈ T2, Hfn L m / (m : ℝ)) ≤
      (373 / 1280 - 1 / 2 + 17 / 24 * Real.log 2) + (24 * Real.log 2 + 12 + 288) / L := by
  intro L T2
  have hLpos : 0 < L := by linarith
  let pairs : Finset (ℕ × ℕ) :=
    (primeSet x 0 (1 / 2)).biUnion fun p =>
      (primeSet x (Real.log (p : ℝ) / L) (1 - Real.log (p : ℝ) / L)).image fun q => (p, q)
  have hT2_sub : T2 ⊆ pairs.image (fun pq => pq.1 * pq.2) := by
    intro m hm
    obtain ⟨hI, hsq, hlen, _, _, hhi⟩ := mem_filter.mp hm
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := semiprime_of_mem_T2 hsq hlen
    have hmx : p * q ≤ x := (mem_Icc.mp hI).2
    have hlogpq : Real.log ((p * q : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)]
    have hsum_lt : Real.log (p : ℝ) + Real.log (q : ℝ) < L := by
      rw [← hlogpq]; nlinarith
    have hlp_lt_lq : Real.log (p : ℝ) < Real.log (q : ℝ) :=
      Real.log_lt_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq)
    have hp_mem : p ∈ primeSet x 0 (1 / 2) := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, ?_⟩, hp, ?_, ?_⟩
      · exact (Nat.le_mul_of_pos_right p hq.pos).trans hmx
      · rw [zero_mul]; exact Real.log_pos (by exact_mod_cast hp.one_lt)
      · linarith
    have hq_mem : q ∈ primeSet x (Real.log (p : ℝ) / L) (1 - Real.log (p : ℝ) / L) := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.one_lt.le, ?_⟩, hq, ?_, ?_⟩
      · exact (Nat.le_mul_of_pos_left q hp.pos).trans hmx
      · rw [div_mul_cancel₀ _ hLpos.ne']; exact hlp_lt_lq
      · rw [sub_mul, one_mul, div_mul_cancel₀ _ hLpos.ne']; linarith
    exact mem_image.mpr ⟨(p, q), mem_biUnion.mpr ⟨p, hp_mem, mem_image.mpr ⟨q, hq_mem, rfl⟩⟩, rfl⟩
  have hle_img :
      (∑ m ∈ T2, Hfn L m / (m : ℝ)) ≤
        ∑ pq ∈ pairs, Hfn L (pq.1 * pq.2) / ((pq.1 * pq.2 : ℕ) : ℝ) := by
    have h1 : (∑ m ∈ T2, Hfn L m / (m : ℝ)) ≤
        ∑ m ∈ pairs.image (fun pq => pq.1 * pq.2), Hfn L m / (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT2_sub fun m _ _ =>
        div_nonneg (le_max_right _ _) (Nat.cast_nonneg m)
    have h2 : (∑ m ∈ pairs.image (fun pq => pq.1 * pq.2), Hfn L m / (m : ℝ)) ≤
        ∑ pq ∈ pairs, Hfn L (pq.1 * pq.2) / ((pq.1 * pq.2 : ℕ) : ℝ) :=
      Finset.sum_image_le_of_nonneg fun pq _ =>
        div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
    exact h1.trans h2
  have hpairs_sum :
      (∑ pq ∈ pairs, Hfn L (pq.1 * pq.2) / ((pq.1 * pq.2 : ℕ) : ℝ)) =
        ∑ p ∈ primeSet x 0 (1 / 2),
          (Real.log (p : ℝ) / (L * (p : ℝ))) *
            ∑ q ∈ primeSet x (Real.log (p : ℝ) / L) (1 - Real.log (p : ℝ) / L),
              Phi (Real.log (p : ℝ) / L) (Real.log (q : ℝ) / L) *
                (Real.log (q : ℝ) / (L * (q : ℝ))) := by
    unfold pairs
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_image (fun q₁ _ q₂ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp' := mem_filter.mp hp
      have hq' := mem_filter.mp hq
      have hlp_lt_lq : Real.log (p : ℝ) < Real.log (q : ℝ) := by
        have := hq'.2.2.1
        rwa [div_mul_cancel₀ _ hLpos.ne'] at this
      have hpq : p < q := by
        by_contra hle
        have hleR : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show q ≤ p by omega)
        have := Real.log_le_log (by exact_mod_cast hq'.2.1.pos) hleR
        linarith
      have hhi : Real.log ((p * q : ℕ) : ℝ) / L ≤ 1 := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp'.2.1.ne_zero)
          (by exact_mod_cast hq'.2.1.ne_zero), div_le_one hLpos]
        have := hq'.2.2.2
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hLpos.ne'] at this
        linarith
      rw [Hfn_semiprime hLpos hp'.2.1 hq'.2.1 hpq hhi]
      push_cast
      ring
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hinner_le : ∀ p ∈ primeSet x 0 (1 / 2),
      (∑ q ∈ primeSet x (Real.log (p : ℝ) / L) (1 - Real.log (p : ℝ) / L),
        Phi (Real.log (p : ℝ) / L) (Real.log (q : ℝ) / L) *
          (Real.log (q : ℝ) / (L * (q : ℝ)))) ≤
      Gfn (Real.log (p : ℝ) / L) + 24 / L := by
    intro p hp
    have hp' := mem_filter.mp hp
    set α := Real.log (p : ℝ) / L
    have hα0 : 0 < α := div_pos (Real.log_pos (by exact_mod_cast hp'.2.1.one_lt)) hLpos
    have hα_le : α ≤ 1 / 2 := (div_le_iff₀ hLpos).mpr hp'.2.2.2
    have hant := sum_antitone_prime_le hx3 hα0.le (by linarith) (by linarith)
      (Phi_antitone_right hα0 hα_le)
      (fun b hb => Phi_nonneg hα0 hb.1 (by linarith [hb.2]))
    have hPhi_a : Phi α α ≤ 2 := Phi_le_two hα0 le_rfl
    have hG_eq : ∫ b in α..(1 - α), Phi α b = Gfn α := by
      unfold Gfn
      rw [if_neg hα0.not_ge]
      split_ifs with hhalf
      · have heq : α = 1 / 2 := le_antisymm hα_le hhalf
        rw [heq]
        norm_num
      · rfl
    dsimp only at hant
    rw [hG_eq] at hant
    have hmul_phi : 12 / L * Phi α α ≤ 24 / L := by
      have h1 := mul_le_mul_of_nonneg_left hPhi_a (by positivity : (0 : ℝ) ≤ 12 / L)
      have h2 : 12 / L * 2 = 24 / L := by ring
      linarith
    linarith
  have houter :
      (∑ p ∈ primeSet x 0 (1 / 2),
        (Real.log (p : ℝ) / (L * (p : ℝ))) *
          ∑ q ∈ primeSet x (Real.log (p : ℝ) / L) (1 - Real.log (p : ℝ) / L),
            Phi (Real.log (p : ℝ) / L) (Real.log (q : ℝ) / L) *
              (Real.log (q : ℝ) / (L * (q : ℝ)))) ≤
      (∫ a in (0 : ℝ)..(1 / 2), Gfn a) + (24 * Real.log 2) / L +
        (24 / L) * (1 / 2 + 12 / L) := by
    have h1 :
        (∑ p ∈ primeSet x 0 (1 / 2),
          (Real.log (p : ℝ) / (L * (p : ℝ))) *
            ∑ q ∈ primeSet x (Real.log (p : ℝ) / L) (1 - Real.log (p : ℝ) / L),
              Phi (Real.log (p : ℝ) / L) (Real.log (q : ℝ) / L) *
                (Real.log (q : ℝ) / (L * (q : ℝ)))) ≤
        ∑ p ∈ primeSet x 0 (1 / 2),
          (Gfn (Real.log (p : ℝ) / L) * (Real.log (p : ℝ) / (L * (p : ℝ))) +
            (24 / L) * (Real.log (p : ℝ) / (L * (p : ℝ)))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (mem_filter.mp hp).2.1
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hmul := mul_le_mul_of_nonneg_left (hinner_le p hp) (by positivity : 0 ≤ Real.log (p : ℝ) / (L * (p : ℝ)))
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hG_sum := sum_antitone_prime_le hx3 le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) Gfn_antitoneOn (fun _ _ => Gfn_nonneg)
    have hG0 : Gfn 0 = 2 * Real.log 2 := by unfold Gfn; rw [if_pos le_rfl]
    dsimp only at hG_sum
    rw [hG0] at hG_sum
    have hμ_half := prime_measure_le hx3 le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hμ_half
    rw [sub_zero] at hμ_half
    have hmul2 := mul_le_mul_of_nonneg_left hμ_half (by positivity : (0 : ℝ) ≤ 24 / L)
    have h24 : 12 / L * (2 * Real.log 2) = 24 * Real.log 2 / L := by ring
    linarith
  have hG_int := integral_Gfn_le
  have hL2 : (24 / L) * (1 / 2 + 12 / L) ≤ (12 + 288) / L := by
    have h1L : 1 / L ≤ 1 := (div_le_one hLpos).mpr (by linarith)
    have hsq : 288 / L ^ 2 ≤ 288 / L := by
      rw [div_le_div_iff₀ (by positivity) hLpos]
      nlinarith
    have heq : (24 / L) * (1 / 2 + 12 / L) = 12 / L + 288 / L ^ 2 := by ring
    rw [heq, add_div]
    linarith
  have hadd_err : (24 * Real.log 2) / L + (12 + 288) / L = (24 * Real.log 2 + 12 + 288) / L := by
    ring
  linarith [hle_img, hpairs_sum, houter, hG_int, hL2, hadd_err]

private lemma bound_W2_err_aux {x : ℕ} {v : ℝ} (hv : 0 < v)
    (hL12 : 12 ≤ Real.log (x : ℝ))
    (hμ1 : (∑ p ∈ primeSet x 0 1, Real.log (p : ℝ) / (Real.log (x : ℝ) * (p : ℝ))) ≤ 2) :
    let L := Real.log (x : ℝ)
    let T2 := (Icc (1 : ℕ) x).filter fun m : ℕ => Squarefree m ∧ m.primeFactorsList.length = 2 ∧
      (∀ q ∈ m.primeFactors, v ^ 2 * L < Real.log (q : ℝ)) ∧
      v ^ 2 / 2 * L ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ (1 - v ^ 2 / 2) * L
    (16 / L) * (∑ m ∈ T2, 1 / (m : ℝ)) ≤ (64 / v ^ 4) / L := by
  intro L T2
  have hLpos : 0 < L := by linarith
  have hrec : (∑ m ∈ T2, 1 / (m : ℝ)) ≤ 4 / v ^ 4 := by
    let bigP := (primeSet x 0 1) ×ˢ (primeSet x 0 1)
    have hT2_big : T2 ⊆ bigP.image (fun pq => pq.1 * pq.2) := by
      intro m hm
      obtain ⟨hI, hsq, hlen, _, _, hhi⟩ := mem_filter.mp hm
      obtain ⟨p, q, hp, hq, _, rfl⟩ := semiprime_of_mem_T2 hsq hlen
      have hmx : p * q ≤ x := (mem_Icc.mp hI).2
      have hlogpq : Real.log ((p * q : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero)
          (by exact_mod_cast hq.ne_zero)]
      have hsum_le : Real.log (p : ℝ) + Real.log (q : ℝ) ≤ L := by
        rw [← hlogpq]; nlinarith
      have hp_mem : p ∈ primeSet x 0 1 := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, (Nat.le_mul_of_pos_right p hq.pos).trans hmx⟩,
          hp, by rw [zero_mul]; exact Real.log_pos (show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt),
          by rw [one_mul]; linarith [Real.log_pos (show (1 : ℝ) < (q : ℝ) by exact_mod_cast hq.one_lt)]⟩
      have hq_mem : q ∈ primeSet x 0 1 := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.one_lt.le, (Nat.le_mul_of_pos_left q hp.pos).trans hmx⟩,
          hq, by rw [zero_mul]; exact Real.log_pos (show (1 : ℝ) < (q : ℝ) by exact_mod_cast hq.one_lt),
          by rw [one_mul]; linarith [Real.log_pos (show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt)]⟩
      exact mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hp_mem, hq_mem⟩, rfl⟩
    have hterm : ∀ m ∈ T2,
        1 / (m : ℝ) ≤ (1 / v ^ 4) *
          (∑ pq ∈ bigP.filter (fun pq => pq.1 * pq.2 = m),
            (Real.log (pq.1 : ℝ) / (L * (pq.1 : ℝ))) *
              (Real.log (pq.2 : ℝ) / (L * (pq.2 : ℝ)))) := by
      intro m hm
      obtain ⟨hI, hsq, hlen, hmin, _, _⟩ := mem_filter.mp hm
      obtain ⟨p, q, hp, hq, _, rfl⟩ := semiprime_of_mem_T2 hsq hlen
      have hmx : p * q ≤ x := (mem_Icc.mp hI).2
      have hp_fac : p ∈ (p * q).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p q, (mul_pos hp.pos hq.pos).ne'⟩
      have hq_fac : q ∈ (p * q).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q p, (mul_pos hp.pos hq.pos).ne'⟩
      have hlp : v ^ 2 * L < Real.log (p : ℝ) := hmin p hp_fac
      have hlq : v ^ 2 * L < Real.log (q : ℝ) := hmin q hq_fac
      have hlogpq : Real.log ((p * q : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero)
          (by exact_mod_cast hq.ne_zero)]
      have hsum_le : Real.log (p : ℝ) + Real.log (q : ℝ) ≤ L := by
        have := (mem_filter.mp hm).2.2.2.2.2
        rw [← hlogpq]; nlinarith
      have hpq_mem : (p, q) ∈ bigP.filter (fun pq => pq.1 * pq.2 = p * q) := by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, rfl⟩
        · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, (Nat.le_mul_of_pos_right p hq.pos).trans hmx⟩,
            hp, by rw [zero_mul]; exact Real.log_pos (show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt),
            by rw [one_mul]; linarith [Real.log_pos (show (1 : ℝ) < (q : ℝ) by exact_mod_cast hq.one_lt)]⟩
        · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.one_lt.le, (Nat.le_mul_of_pos_left q hp.pos).trans hmx⟩,
            hq, by rw [zero_mul]; exact Real.log_pos (show (1 : ℝ) < (q : ℝ) by exact_mod_cast hq.one_lt),
            by rw [one_mul]; linarith [Real.log_pos (show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt)]⟩
      have hsingle :
          (Real.log (p : ℝ) / (L * (p : ℝ))) * (Real.log (q : ℝ) / (L * (q : ℝ))) ≤
            ∑ pq ∈ bigP.filter (fun pq => pq.1 * pq.2 = p * q),
              (Real.log (pq.1 : ℝ) / (L * (pq.1 : ℝ))) *
                (Real.log (pq.2 : ℝ) / (L * (pq.2 : ℝ))) := by
        refine Finset.single_le_sum (f := fun pq : ℕ × ℕ =>
          (Real.log (pq.1 : ℝ) / (L * (pq.1 : ℝ))) * (Real.log (pq.2 : ℝ) / (L * (pq.2 : ℝ))))
          (fun pq hpq' => ?_) hpq_mem
        have hpq'' := mem_product.mp (mem_filter.mp hpq').1
        have h1 : 0 ≤ Real.log (pq.1 : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (mem_filter.mp hpq''.1).2.1.one_lt.le)
        have h2 : 0 ≤ Real.log (pq.2 : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (mem_filter.mp hpq''.2).2.1.one_lt.le)
        positivity
      have h1 : 1 ≤ Real.log (p : ℝ) / (v ^ 2 * L) :=
        (one_le_div (by positivity)).mpr hlp.le
      have h2 : 1 ≤ Real.log (q : ℝ) / (v ^ 2 * L) :=
        (one_le_div (by positivity)).mpr hlq.le
      have hprod1 : 1 ≤ (Real.log (p : ℝ) / (v ^ 2 * L)) * (Real.log (q : ℝ) / (v ^ 2 * L)) := by
        nlinarith
      have hmpos : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by exact_mod_cast mul_pos hp.pos hq.pos
      have hbase : 1 / ((p * q : ℕ) : ℝ) ≤
          (1 / v ^ 4) * ((Real.log (p : ℝ) / (L * (p : ℝ))) *
            (Real.log (q : ℝ) / (L * (q : ℝ)))) := by
        calc
          1 / ((p * q : ℕ) : ℝ)
              ≤ ((Real.log (p : ℝ) / (v ^ 2 * L)) * (Real.log (q : ℝ) / (v ^ 2 * L))) /
                  ((p * q : ℕ) : ℝ) := div_le_div_of_nonneg_right hprod1 hmpos.le
          _ = (1 / v ^ 4) * ((Real.log (p : ℝ) / (L * (p : ℝ))) *
                (Real.log (q : ℝ) / (L * (q : ℝ)))) := by push_cast; ring
      exact hbase.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))
    calc
      (∑ m ∈ T2, 1 / (m : ℝ))
          ≤ ∑ m ∈ T2, (1 / v ^ 4) *
              ∑ pq ∈ bigP.filter (fun pq => pq.1 * pq.2 = m),
                (Real.log (pq.1 : ℝ) / (L * (pq.1 : ℝ))) *
                  (Real.log (pq.2 : ℝ) / (L * (pq.2 : ℝ))) := Finset.sum_le_sum hterm
      _ = (1 / v ^ 4) * ∑ m ∈ T2,
            ∑ pq ∈ bigP.filter (fun pq => pq.1 * pq.2 = m),
              (Real.log (pq.1 : ℝ) / (L * (pq.1 : ℝ))) *
                (Real.log (pq.2 : ℝ) / (L * (pq.2 : ℝ))) := by rw [← Finset.mul_sum]
      _ ≤ (1 / v ^ 4) * ∑ m ∈ bigP.image (fun pq => pq.1 * pq.2),
            ∑ pq ∈ bigP.filter (fun pq => pq.1 * pq.2 = m),
              (Real.log (pq.1 : ℝ) / (L * (pq.1 : ℝ))) *
                (Real.log (pq.2 : ℝ) / (L * (pq.2 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hT2_big fun m _ _ => ?_) (by positivity)
            refine Finset.sum_nonneg fun pq hpq' => ?_
            have hpq'' := mem_product.mp (mem_filter.mp hpq').1
            have h1 : 0 ≤ Real.log (pq.1 : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (mem_filter.mp hpq''.1).2.1.one_lt.le)
            have h2 : 0 ≤ Real.log (pq.2 : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (mem_filter.mp hpq''.2).2.1.one_lt.le)
            positivity
      _ = (1 / v ^ 4) * ∑ pq ∈ bigP,
            (Real.log (pq.1 : ℝ) / (L * (pq.1 : ℝ))) *
              (Real.log (pq.2 : ℝ) / (L * (pq.2 : ℝ))) := by
            congr 1
            exact Finset.sum_fiberwise_of_maps_to (fun pq hpq => mem_image_of_mem _ hpq) _
      _ = (1 / v ^ 4) * (∑ p ∈ primeSet x 0 1, Real.log (p : ℝ) / (L * (p : ℝ))) ^ 2 := by
            congr 1
            dsimp only [bigP]
            rw [Finset.sum_product, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
      _ ≤ (1 / v ^ 4) * 2 ^ 2 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hμ1 2) (by positivity)
            refine Finset.sum_nonneg fun p hp => ?_
            have hlogp : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_lt.le)
            positivity
      _ = 4 / v ^ 4 := by ring
  calc
    (16 / L) * (∑ m ∈ T2, 1 / (m : ℝ)) ≤ (16 / L) * (4 / v ^ 4) :=
      mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = (64 / v ^ 4) / L := by ring

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R2.H2 := by
  intro v hv
  have hC_lim : (373 : ℝ) / 1280 + 17 / 24 * Real.log 2 < 7830 / 10000 := by
    have hlt := log_two_lt
    linarith
  have hL_tend : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let B_err : ℝ := 12 + 24 * Real.log 2 + 12 + 288 + 16 / v ^ 2 + 64 / v ^ 4
  have hBpos : 0 < B_err := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  filter_upwards [eventually_ge_atTop 3,
    hL_tend.eventually_ge_atTop (max 12 (B_err * 3000))] with x hx3 hLbig
  intro L Q T F H W
  have hL12 : 12 ≤ L := le_trans (le_max_left _ _) hLbig
  have hLpos : 0 < L := by linarith
  have hL_err : B_err / L ≤ 1 / 3000 := by
    have h1 : B_err * 3000 ≤ L := le_trans (le_max_right _ _) hLbig
    rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 3000)]
    linarith
  have hμ1 : (∑ p ∈ primeSet x 0 1, Real.log (p : ℝ) / (L * (p : ℝ))) ≤ 2 := by
    have h := prime_measure_le hx3 le_rfl (by norm_num) le_rfl
    have h12 : 12 / L ≤ 1 := (div_le_one hLpos).mpr hL12
    linarith
  have hW1 : W 1 ≤ 1 / 2 + 12 / L + (16 / v ^ 2) / L :=
    bound_W1_aux hx3 hv hL12 hμ1
  have hW2 : W 2 ≤ (373 / 1280 - 1 / 2 + 17 / 24 * Real.log 2) +
      (24 * Real.log 2 + 12 + 288 + 64 / v ^ 4) / L := by
    have hsplit : W 2 =
        (∑ m ∈ T 2, Hfn L m / (m : ℝ)) + (16 / L) * ∑ m ∈ T 2, 1 / (m : ℝ) := by
      unfold W
      simp_rw [add_div, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hsplit, add_div]
    have hm2 := bound_W2_main_aux hx3 hv hL12
    have he2 := bound_W2_err_aux hv hL12 hμ1
    linarith
  have hsum_err :
      12 / L + (16 / v ^ 2) / L + (24 * Real.log 2 + 12 + 288 + 64 / v ^ 4) / L =
        B_err / L := by
    dsimp only [B_err]; ring
  linarith [hW1, hW2, hsum_err, hC_lim, hL_err]
