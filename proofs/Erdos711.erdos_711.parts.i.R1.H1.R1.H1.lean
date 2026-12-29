import OMAReductions.R_Erdos711_erdos_711_parts_i_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Erdos711.erdos_711.parts.i.R1.H1.R1.H1

We prove the uniform lower bound on y-rough multiples of each prime a in (y, X] inside
(m, m + B * X] using:
1. Elementary Mertens first theorem via Legendre formula for log(n!) and Chebyshev bound,
   yielding the dimension-1 Mertens ratio bound prod_{a < p <= b} (1 - 1/p)^{-1}
   <= (101 / 100) * (log b / log a) for a >= W.
2. Rosser-Iwaniec linear sieve with integer cutoffs beta_- = 3 and beta_+ = 4, bounded by
   a single exponential Phi(s) = 20 * exp(-s) via discrete Abel summation.
3. Restriction to k = 1 (mod P_W) to avoid small primes p <= W at a fixed constant cost.
-/

namespace OMA.P_Erdos711_erdos_711_parts_i_R1_H1_R1_H1

open Finset Filter Real
open scoped Classical

/- Section 1: Elementary Mertens First Theorem and Ratio Bound -/

private def smallPrimorial (W : ℕ) : ℕ := ∏ p ∈ (Finset.Icc 1 W).filter Nat.Prime, p

private lemma smallPrimorial_pos (W : ℕ) : 0 < smallPrimorial W := by
  unfold smallPrimorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private lemma dvd_smallPrimorial_of_prime_le {W p : ℕ} (hp : p.Prime) (hpW : p ≤ W) :
    p ∣ smallPrimorial W := by
  unfold smallPrimorial
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpW⟩, hp⟩)

private lemma coprime_smallPrimorial_of_pos_gt {W d : ℕ} (hd0 : d ≠ 0)
    (hd : ∀ p ∈ d.primeFactors, W < p) :
    Nat.Coprime d (smallPrimorial W) := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpP
  have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
  have hgt := hd p hmem
  unfold smallPrimorial at hpP
  rw [Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp)] at hpP
  obtain ⟨q, hq, hpq⟩ := hpP
  have hq' := Finset.mem_filter.mp hq
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq'.2).mp hpq
  have hqW := (Finset.mem_Icc.mp hq'.1).2
  omega

private noncomputable def mertensSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, Real.log (p : ℝ) / (p : ℝ)

private lemma log_factorial_eq_sum_padicVal (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ n.primesLE, (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hfac := Nat.prod_factorization_pow_eq_self hne
  have hcast : ((n.factorial : ℕ) : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, ((p : ℝ) ^ (n.factorial.factorization p)) := by
    conv_lhs => rw [← hfac]
    rw [Finsupp.prod]
    simp only [Nat.support_factorization, Nat.cast_prod, Nat.cast_pow]
  rw [hcast, Real.log_prod]
  · have hpf : n.factorial.primeFactors = n.primesLE := by
      ext p
      simp only [Nat.mem_primeFactors, Nat.mem_primesLE, ne_eq, hne, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hpd⟩
        exact ⟨hp.dvd_factorial.mp hpd, hp⟩
      · rintro ⟨hpn, hp⟩
        exact ⟨hp, hp.dvd_factorial.mpr hpn⟩
    rw [hpf]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
    rw [Real.log_pow, Nat.factorization_def _ hpp]
  · intro p hp
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    exact pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)

private lemma log_factorial_le (n : ℕ) (_hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hle : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
        Real.log_le_log hpos (by exact_mod_cast hle)
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow _ _

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hn_pos.le (n + 1)
    have hsingle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hsingle.trans hsum
  have hpow_le : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hterm
  have hlog := Real.log_le_log (pow_pos hn_pos n) hpow_le
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
  linarith

private lemma padicValNat_factorial_ge_div (n p : ℕ) (hp : p.Prime) :
    n / p ≤ padicValNat p n.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_factorial (b := Nat.log p n + 2) (by omega)]
  have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  simpa using Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem

private lemma padicValNat_factorial_le_div_sub_one (n p : ℕ) (hp : p.Prime) :
    (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sub_one_mul_padicValNat_factorial (p := p) n
  have hle : (p - 1) * padicValNat p n.factorial ≤ n := by omega
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [le_div_iff₀ hp1]
  have hcast : ((p - 1 : ℕ) : ℝ) * (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hle
  rw [Nat.cast_sub hp.one_le, Nat.cast_one] at hcast
  linarith

private lemma log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  linarith

private lemma inv_mul_sqrt_le_diff (m : ℕ) (hm : 2 ≤ m) :
    1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
      2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs1 : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
  have hle : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m - 1 ≤ m))
  have hdiff_sq : Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 = 1 := by
    rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  have hdiff : Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) =
      1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
    field_simp
    nlinarith [hdiff_sq]
  have hsum_le : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    linarith
  have hprod_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    calc Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
        ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hle hs.le
      _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have hrhs : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
      (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
        (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by
    field_simp
  rw [hrhs, hdiff]
  have hden : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
      (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤ 2 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    have h1 := mul_le_mul hprod_le hsum_le (by positivity) hm_pos.le
    linarith
  have hpos1 : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
      (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by positivity
  have hfrac : 1 / (2 * ((m : ℝ) * Real.sqrt (m : ℝ))) ≤
      1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) :=
    one_div_le_one_div_of_le hpos1 hden
  have hrew : 1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) /
      (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) =
      1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
    field_simp
  have hhalf : 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) =
      2 * (1 / (2 * ((m : ℝ) * Real.sqrt (m : ℝ)))) := by
    field_simp
  rw [hrew, hhalf]
  linarith

private lemma sum_log_div_p_mul_pred_le (n : ℕ) :
    ∑ p ∈ n.primesLE, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : n.primesLE ⊆ Finset.Icc 2 n := by
    intro p hp
    have ⟨hpn, hpp⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hpp.two_le, hpn⟩
  have hnn : ∀ m ∈ Finset.Icc 2 n, 0 ≤ Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1.le
    have hden : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    exact div_nonneg hlog hden.le
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hnn m hm).trans ?_
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_half : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hlog := log_le_two_sqrt (m : ℝ) hm_pos
    have h1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        4 * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
      rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      calc Real.log (m : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))
          ≤ (2 * Real.sqrt (m : ℝ)) * ((m : ℝ) * Real.sqrt (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = 2 * (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = 2 * (m : ℝ) * (m : ℝ) := by rw [hsq]
        _ ≤ 4 * ((m : ℝ) * ((m : ℝ) - 1)) := by nlinarith
    have h2 := inv_mul_sqrt_le_diff m hm2
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have htel : ∀ k : ℕ, ∑ m ∈ Finset.Icc 2 k,
      (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k _ =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : 1 ≤ k := by omega
        have hclosed : ∀ j : ℕ, 1 ≤ j →
            ∑ m ∈ Finset.Icc 2 j,
              (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
            1 - 1 / Real.sqrt (j : ℝ) := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => simp
          | succ j hj ihj =>
            have hsp : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ihj]
            simp only [Nat.add_sub_cancel]
            ring
        rw [hclosed (k + 1) (by omega)]
        have hnn_sqrt : 0 ≤ 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
  linarith [htel n]

private lemma mertensSum_le (n : ℕ) (hn : 1 ≤ n) :
    mertensSum n ≤ Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n : ℝ) * mertensSum n - Chebyshev.theta (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_padicVal, Chebyshev.theta_eq_sum_primesLE_log, mertensSum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : n < p * (n / p + 1) := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hpp.pos
        nlinarith
      have hlt' : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      have hdiv := (div_lt_iff₀' hp_pos).mpr hlt'
      linarith
    have hpad : ((n / p : ℕ) : ℝ) ≤ (padicValNat p n.factorial : ℝ) := by
      exact_mod_cast padicValNat_factorial_ge_div n p hpp
    have hmul := mul_le_mul_of_nonneg_right (hdiv_ge.trans hpad) hlog_nn
    have hrew : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
    linarith
  have h2 := log_factorial_le n hn
  have h3 := Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hlog4 : Real.log 4 < 2 := by
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have h4 : (n : ℝ) * mertensSum n ≤ (n : ℝ) * (Real.log (n : ℝ) + 2) := by nlinarith
  exact le_of_mul_le_mul_left h4 hn_pos

private lemma mertensSum_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 9 ≤ mertensSum n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * mertensSum n +
        (n : ℝ) * ∑ p ∈ n.primesLE, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [log_factorial_eq_sum_padicVal, mertensSum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hpad := padicValNat_factorial_le_div_sub_one n p hpp
    have hid : (n : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      field_simp
      ring
    calc (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ)
        ≤ (n : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hpad hlog_nn
      _ = _ := hid
  have h2 := log_factorial_ge n hn
  have h3 := sum_log_div_p_mul_pred_le n
  have h4 : (n : ℝ) * (Real.log (n : ℝ) - 9) ≤ (n : ℝ) * mertensSum n := by nlinarith
  exact le_of_mul_le_mul_left h4 hn_pos

private lemma mertensSum_diff_nat (n : ℕ) (hn : 1 ≤ n) :
    mertensSum n - mertensSum (n - 1) =
      if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0 := by
  unfold mertensSum
  have hsub : n.primesLE = (if n.Prime then {n} else ∅) ∪ (n - 1).primesLE := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, h2⟩
    · simp only [Nat.mem_primesLE, Finset.mem_union, Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨hpn, hpp⟩
        have hne : p ≠ n := fun h => hp (h ▸ hpp)
        exact ⟨by omega, hpp⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
  rw [hsub]
  split_ifs with hp
  · have hnot : n ∉ (n - 1).primesLE := by simp only [Nat.mem_primesLE]; omega
    rw [Finset.singleton_union, Finset.sum_insert hnot]
    ring
  · simp

private lemma sum_by_parts_Ioc (f g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (f n - f (n - 1)) * g n =
      f b * g b - f a * g a +
        ∑ n ∈ Finset.Ico a b, f n * (g n - g (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, ih, Finset.sum_Ico_succ_top hm]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_Ico_telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma sum_inv_prime_Ioc_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 11 / Real.log (a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hsum_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) =
      ∑ n ∈ Finset.Ioc a b, (mertensSum n - mertensSum (n - 1)) * (1 / Real.log (n : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hlogn : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    rw [mertensSum_diff_nat n (by omega)]
    split_ifs with hp
    · field_simp
    · simp
  rw [hsum_eq, sum_by_parts_Ioc mertensSum (fun n => 1 / Real.log (n : ℝ)) a b hab]
  have hMb : mertensSum b * (1 / Real.log (b : ℝ)) ≤ 1 + 2 / Real.log (b : ℝ) := by
    have h := mertensSum_le b (by omega)
    have hmul := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 / Real.log (b : ℝ))
    have hrew : (Real.log (b : ℝ) + 2) * (1 / Real.log (b : ℝ)) = 1 + 2 / Real.log (b : ℝ) := by
      field_simp
    linarith
  have hMa : 1 - 9 / Real.log (a : ℝ) ≤ mertensSum a * (1 / Real.log (a : ℝ)) := by
    have h := mertensSum_ge a (by omega)
    have hmul := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 / Real.log (a : ℝ))
    have hrew : (Real.log (a : ℝ) - 9) * (1 / Real.log (a : ℝ)) = 1 - 9 / Real.log (a : ℝ) := by
      field_simp
    linarith
  have hmid : ∑ n ∈ Finset.Ico a b,
      mertensSum n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (2 / Real.log (a : ℝ) - 2 / Real.log (b : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Ico a b,
        mertensSum n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) +
            2 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogn1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
      have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hlogn
          (Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))))
      have hMn := mertensSum_le n (by omega)
      have hstep : Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
        rw [← Real.log_div hlogn1.ne' hlogn.ne']
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hlogn1 hlogn)
        have heq : 1 - (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ))⁻¹ =
            Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          field_simp
        linarith
      have hmul := mul_le_mul_of_nonneg_right hMn hdiff_nn
      linarith
    calc ∑ n ∈ Finset.Ico a b,
          mertensSum n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Ico a b,
            ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) +
              2 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ n ∈ Finset.Ico a b,
            (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) +
          2 * ∑ n ∈ Finset.Ico a b,
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) +
          2 * (1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ)) := by
          rw [sum_Ico_telescope (fun n => Real.log (Real.log (n : ℝ))) a b hab]
          have hrev : ∑ n ∈ Finset.Ico a b,
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
              1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ) := by
            have := sum_Ico_telescope (fun n => -(1 / Real.log (n : ℝ))) a b hab
            have hcongr : ∑ n ∈ Finset.Ico a b,
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
                ∑ n ∈ Finset.Ico a b,
                  (-(1 / Real.log ((n + 1 : ℕ) : ℝ)) - -(1 / Real.log (n : ℝ))) :=
              Finset.sum_congr rfl fun _ _ => by ring
            rw [hcongr, this]
            ring
          rw [hrev]
      _ = Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
          (2 / Real.log (a : ℝ) - 2 / Real.log (b : ℝ)) := by
          rw [Real.log_div hlogb.ne' hloga.ne']
          ring
  have h11 : 9 / Real.log (a : ℝ) + 2 / Real.log (a : ℝ) = 11 / Real.log (a : ℝ) := by ring
  linarith

private lemma inv_one_sub_le_exp_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (1 - t)⁻¹ ≤ Real.exp (t + t ^ 2) := by
  have h1t : 0 < 1 - t := by linarith
  rw [inv_le_iff_one_le_mul₀' h1t]
  have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ t + t ^ 2 by positivity) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at hexp
  norm_num at hexp
  nlinarith [sq_nonneg t]

private lemma sum_inv_sq_Ioc_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have hsub : (Finset.Ioc a b).filter Nat.Prime ⊆ Finset.Ioc a b := Finset.filter_subset _ _
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have hterm : ∀ n ∈ Finset.Ioc a b,
      1 / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hne1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : (n : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  refine (Finset.sum_le_sum hterm).trans ?_
  have htel : ∀ k : ℕ, a ≤ k →
      ∑ n ∈ Finset.Ioc a k, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 / (a : ℝ) - 1 / (k : ℝ) := by
    intro k hak
    induction k, hak using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk, ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel b hab]
  have : 0 ≤ 1 / (b : ℝ) := by positivity
  linarith

private lemma prod_inv_one_sub_le_real {W : ℕ} (hW3 : 3 ≤ W) (hlogW : (2770 : ℝ) ≤ Real.log (W : ℝ))
    {a b : ℝ} (ha : (W : ℝ) ≤ a) (hab : a ≤ b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b) :
    ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (101 / 100 : ℝ) * (Real.log b / Real.log a) := by
  let aN := ⌊a⌋₊
  let bN := ⌊b⌋₊
  have haW : W ≤ aN := Nat.le_floor ha
  have ha2 : 2 ≤ aN := by omega
  have habN : aN ≤ bN := Nat.floor_mono hab
  have hW_pos : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have ha_pos : (0 : ℝ) < a := lt_of_lt_of_le hW_pos ha
  have haN_pos : (0 : ℝ) < aN := by exact_mod_cast (by omega : 0 < aN)
  have hbN_pos : (0 : ℝ) < bN := by exact_mod_cast (by omega : 0 < bN)
  have hlogaN : (2770 : ℝ) ≤ Real.log (aN : ℝ) :=
    hlogW.trans (Real.log_le_log hW_pos (by exact_mod_cast haW))
  have hloga : (2770 : ℝ) ≤ Real.log a :=
    hlogaN.trans (Real.log_le_log haN_pos (Nat.floor_le ha_pos.le))
  have hlogbN_le : Real.log (bN : ℝ) ≤ Real.log b :=
    Real.log_le_log hbN_pos (Nat.floor_le (ha_pos.le.trans hab))
  have hSsub : S ⊆ (Finset.Ioc aN bN).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hap, hpb⟩ := hS p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpp⟩
    · have : (aN : ℝ) < (p : ℝ) := (Nat.floor_le ha_pos.le).trans_lt hap
      exact_mod_cast this
    · exact Nat.le_floor hpb
  have hstep1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (∑ p ∈ (Finset.Ioc aN bN).filter Nat.Prime, (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) := by
    calc ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹
        ≤ ∏ p ∈ S, Real.exp (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2) := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
          · have hpp := (hS p hp).1
            have : (1 : ℝ) / (p : ℝ) < 1 := by
              rw [div_lt_one (by exact_mod_cast hpp.pos)]
              exact_mod_cast hpp.one_lt
            exact inv_nonneg.mpr (by linarith)
          · apply inv_one_sub_le_exp_add_sq (by positivity)
            have hp3 : (3 : ℝ) ≤ p := by
              have hW3' : (3 : ℝ) ≤ W := by exact_mod_cast hW3
              have : (W : ℝ) < p := ha.trans_lt (hS p hp).2.1
              linarith
            exact one_div_le_one_div_of_le (by norm_num) hp3
      _ = Real.exp (∑ p ∈ S, (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) := by
          rw [← Real.exp_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ Real.exp (∑ p ∈ (Finset.Ioc aN bN).filter Nat.Prime, (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by positivity)
  have hsum_le : ∑ p ∈ (Finset.Ioc aN bN).filter Nat.Prime, (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) ≤
      Real.log (Real.log (bN : ℝ) / Real.log (aN : ℝ)) + 12 / Real.log (aN : ℝ) := by
    rw [Finset.sum_add_distrib]
    have h1 := sum_inv_prime_Ioc_le aN bN ha2 habN
    have h2 := sum_inv_sq_Ioc_le aN bN ha2 habN
    have hlog_le_self : Real.log (aN : ℝ) ≤ (aN : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos haN_pos]
    have hinv : 1 / (aN : ℝ) ≤ 1 / Real.log (aN : ℝ) :=
      one_div_le_one_div_of_le (by linarith) hlog_le_self
    have h12 : 11 / Real.log (aN : ℝ) + 1 / Real.log (aN : ℝ) = 12 / Real.log (aN : ℝ) := by ring
    linarith
  have hlog_a_aN : Real.log a / Real.log (aN : ℝ) ≤ 1001 / 1000 := by
    have ha_lt : a < (aN : ℝ) + 1 := Nat.lt_floor_add_one a
    have hlog_diff : Real.log a - Real.log (aN : ℝ) ≤ 1 / (aN : ℝ) := by
      rw [← Real.log_div ha_pos.ne' haN_pos.ne']
      calc Real.log (a / (aN : ℝ)) ≤ a / (aN : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos haN_pos)
        _ ≤ ((aN : ℝ) + 1) / (aN : ℝ) - 1 := by
            have := div_le_div_of_nonneg_right ha_lt.le haN_pos.le
            linarith
        _ = 1 / (aN : ℝ) := by field_simp; ring
    have haN_ge : (2770 : ℝ) ≤ (aN : ℝ) := by
      have : Real.log (aN : ℝ) ≤ (aN : ℝ) := by linarith [Real.log_le_sub_one_of_pos haN_pos]
      linarith
    have hinv1 : 1 / (aN : ℝ) ≤ 1 / 2770 := one_div_le_one_div_of_le (by norm_num) haN_ge
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hexp_err : Real.exp (12 / Real.log (aN : ℝ)) ≤ 1005 / 1000 := by
    have hx : 12 / Real.log (aN : ℝ) ≤ 1 / 230 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h1 : Real.exp (12 / Real.log (aN : ℝ)) ≤ Real.exp (1 / 230) := Real.exp_le_exp.mpr hx
    have h2 : Real.exp (1 / 230 : ℝ) ≤ (1 - (1 / 230 : ℝ))⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos _) (by norm_num), ← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 230 : ℝ))]
    have h3 : (1 - (1 / 230 : ℝ))⁻¹ ≤ 1005 / 1000 := by norm_num
    linarith
  have hlogbN_pos : 0 < Real.log (bN : ℝ) :=
    lt_of_lt_of_le (by linarith) (Real.log_le_log haN_pos (by exact_mod_cast habN))
  have hlogb_nn : 0 ≤ Real.log b := by linarith [hlogbN_le]
  have hloga_pos : 0 < Real.log a := by linarith
  have hlogaN_pos : 0 < Real.log (aN : ℝ) := by linarith
  calc ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹
      ≤ Real.exp (Real.log (Real.log (bN : ℝ) / Real.log (aN : ℝ)) + 12 / Real.log (aN : ℝ)) :=
        hstep1.trans (Real.exp_le_exp.mpr hsum_le)
    _ = (Real.log (bN : ℝ) / Real.log (aN : ℝ)) * Real.exp (12 / Real.log (aN : ℝ)) := by
        rw [Real.exp_add, Real.exp_log (div_pos hlogbN_pos hlogaN_pos)]
    _ ≤ (Real.log b / Real.log (aN : ℝ)) * (1005 / 1000) := by
        apply mul_le_mul _ hexp_err (Real.exp_pos _).le (div_nonneg hlogb_nn hlogaN_pos.le)
        exact div_le_div_of_nonneg_right hlogbN_le hlogaN_pos.le
    _ = (Real.log b / Real.log a) * ((Real.log a / Real.log (aN : ℝ)) * (1005 / 1000)) := by
        field_simp [hloga_pos.ne', hlogaN_pos.ne']
    _ ≤ (Real.log b / Real.log a) * ((1001 / 1000) * (1005 / 1000)) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hlogb_nn hloga_pos.le)
        exact mul_le_mul_of_nonneg_right hlog_a_aN (by norm_num)
    _ ≤ (101 / 100 : ℝ) * (Real.log b / Real.log a) := by
        have hnn : 0 ≤ Real.log b / Real.log a := div_nonneg hlogb_nn hloga_pos.le
        nlinarith

/- Section 2: Rosser-Iwaniec Linear Sieve (beta_- = 3, beta_+ = 4) -/

private noncomputable def sieveSum (sign : Bool) (D : ℝ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], f => f 1
  | p :: ps, f =>
    match sign with
    | true =>
      if (p : ℝ) ^ 4 ≤ D then
        sieveSum true D ps f - sieveSum false (D / (p : ℝ)) ps (fun d => f (p * d))
      else
        sieveSum true D ps f
    | false =>
      if (p : ℝ) ^ 3 ≤ D then
        sieveSum false D ps f - sieveSum true (D / (p : ℝ)) ps (fun d => f (p * d))
      else
        0

private noncomputable def sieveAbs (sign : Bool) (D : ℝ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], f => f 1
  | p :: ps, f =>
    match sign with
    | true =>
      if (p : ℝ) ^ 4 ≤ D then
        sieveAbs true D ps f + sieveAbs false (D / (p : ℝ)) ps (fun d => f (p * d))
      else
        sieveAbs true D ps f
    | false =>
      if (p : ℝ) ^ 3 ≤ D then
        sieveAbs false D ps f + sieveAbs true (D / (p : ℝ)) ps (fun d => f (p * d))
      else
        0

private noncomputable def sieveSupp (sign : Bool) (D : ℝ) : List ℕ → Finset ℕ
  | [] => {1}
  | p :: ps =>
    match sign with
    | true =>
      if (p : ℝ) ^ 4 ≤ D then
        sieveSupp true D ps ∪ (sieveSupp false (D / (p : ℝ)) ps).image (p * ·)
      else
        sieveSupp true D ps
    | false =>
      if (p : ℝ) ^ 3 ≤ D then
        sieveSupp false D ps ∪ (sieveSupp true (D / (p : ℝ)) ps).image (p * ·)
      else
        ∅

private lemma sieveSum_add (sign : Bool) (D : ℝ) (ps : List ℕ) (f g : ℕ → ℝ) :
    sieveSum sign D ps (fun d => f d + g d) = sieveSum sign D ps f + sieveSum sign D ps g := by
  induction ps generalizing sign D f g with
  | nil => simp [sieveSum]
  | cons p ps ih =>
    cases sign <;> simp only [sieveSum] <;> split_ifs
    · rw [ih, ih]; ring
    · ring
    · rw [ih, ih]; ring
    · exact ih true D f g

private lemma sieveSum_smul (sign : Bool) (D c : ℝ) (ps : List ℕ) (f : ℕ → ℝ) :
    sieveSum sign D ps (fun d => c * f d) = c * sieveSum sign D ps f := by
  induction ps generalizing sign D f with
  | nil => simp [sieveSum]
  | cons p ps ih =>
    cases sign <;> simp only [sieveSum] <;> split_ifs
    · rw [ih, ih]; ring
    · ring
    · rw [ih, ih]; ring
    · exact ih true D f

private lemma sieveSum_zero (sign : Bool) (D : ℝ) (ps : List ℕ) :
    sieveSum sign D ps (fun _ => 0) = 0 := by
  simpa using sieveSum_smul sign D 0 ps (fun _ => 0)

private lemma sieveSum_finset_sum {α : Type*} (s : Finset α) (sign : Bool) (D : ℝ) (ps : List ℕ)
    (f : α → ℕ → ℝ) :
    sieveSum sign D ps (fun d => ∑ a ∈ s, f a d) = ∑ a ∈ s, sieveSum sign D ps (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [sieveSum_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [sieveSum_add, ih]

private lemma abs_sieveSum_le (sign : Bool) (D : ℝ) (ps : List ℕ) (f : ℕ → ℝ) :
    |sieveSum sign D ps f| ≤ sieveAbs sign D ps (fun d => |f d|) := by
  induction ps generalizing sign D f with
  | nil => simp [sieveSum, sieveAbs]
  | cons p ps ih =>
    cases sign <;> simp only [sieveSum, sieveAbs] <;> split_ifs
    · exact (abs_sub _ _).trans (add_le_add (ih false D f) (ih true (D / p) (fun d => f (p * d))))
    · simp
    · exact (abs_sub _ _).trans (add_le_add (ih true D f) (ih false (D / p) (fun d => f (p * d))))
    · exact ih true D f

private lemma sieveSum_congr_primes (sign : Bool) (D : ℝ) (qs : List ℕ) (f₁ f₂ : ℕ → ℝ)
    (h : ∀ d, (∀ q ∈ d.primeFactors, q ∈ qs) → d ≠ 0 → Squarefree d → f₁ d = f₂ d)
    (hq : ∀ q ∈ qs, q.Prime) (hnd : qs.Nodup) :
    sieveSum sign D qs f₁ = sieveSum sign D qs f₂ := by
  induction qs generalizing sign D f₁ f₂ with
  | nil =>
    simp only [sieveSum]
    exact h 1 (by simp) one_ne_zero squarefree_one
  | cons q qs ih =>
    have hq_prime : q.Prime := hq q (List.mem_cons_self ..)
    have hqs_prime : ∀ r ∈ qs, r.Prime := fun r hr => hq r (List.mem_cons_of_mem q hr)
    obtain ⟨hq_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    have h1 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → Squarefree d → f₁ d = f₂ d :=
      fun d hd hd0 hsq => h d (fun r hr => List.mem_cons_of_mem q (hd r hr)) hd0 hsq
    have h2 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → Squarefree d → f₁ (q * d) = f₂ (q * d) := by
      intro d hd hd0 hsq
      have hcop : Nat.Coprime q d := by
        rw [hq_prime.coprime_iff_not_dvd]
        intro hdvd
        exact hq_not (hd q (Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, hd0⟩))
      have hsq' : Squarefree (q * d) :=
        (Nat.squarefree_mul hcop).mpr ⟨hq_prime.squarefree, hsq⟩
      apply h (q * d) _ (mul_ne_zero hq_prime.ne_zero hd0) hsq'
      intro r hr
      rw [Nat.primeFactors_mul hq_prime.ne_zero hd0, Finset.mem_union] at hr
      rcases hr with hr | hr
      · have hrm := Nat.mem_primeFactors.mp hr
        have heq := (Nat.prime_dvd_prime_iff_eq hrm.1 hq_prime).mp hrm.2.1
        subst heq; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem q (hd r hr)
    cases sign <;> simp only [sieveSum] <;> split_ifs
    · rw [ih false D f₁ f₂ h1 hqs_prime hqs_nd, ih true (D / q) _ _ h2 hqs_prime hqs_nd]
    · rfl
    · rw [ih true D f₁ f₂ h1 hqs_prime hqs_nd, ih false (D / q) _ _ h2 hqs_prime hqs_nd]
    · exact ih true D f₁ f₂ h1 hqs_prime hqs_nd

private lemma sieveAbs_le_of_le (sign : Bool) (D : ℝ) (qs : List ℕ) (f₁ f₂ : ℕ → ℝ)
    (h : ∀ d, (∀ q ∈ d.primeFactors, q ∈ qs) → d ≠ 0 → Squarefree d → f₁ d ≤ f₂ d)
    (hq : ∀ q ∈ qs, q.Prime) (hnd : qs.Nodup) :
    sieveAbs sign D qs f₁ ≤ sieveAbs sign D qs f₂ := by
  induction qs generalizing sign D f₁ f₂ with
  | nil =>
    simp only [sieveAbs]
    exact h 1 (by simp) one_ne_zero squarefree_one
  | cons q qs ih =>
    have hq_prime : q.Prime := hq q (List.mem_cons_self ..)
    have hqs_prime : ∀ r ∈ qs, r.Prime := fun r hr => hq r (List.mem_cons_of_mem q hr)
    obtain ⟨hq_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    have h1 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → Squarefree d → f₁ d ≤ f₂ d :=
      fun d hd hd0 hsq => h d (fun r hr => List.mem_cons_of_mem q (hd r hr)) hd0 hsq
    have h2 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → Squarefree d → f₁ (q * d) ≤ f₂ (q * d) := by
      intro d hd hd0 hsq
      have hcop : Nat.Coprime q d := by
        rw [hq_prime.coprime_iff_not_dvd]
        intro hdvd
        exact hq_not (hd q (Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, hd0⟩))
      have hsq' : Squarefree (q * d) :=
        (Nat.squarefree_mul hcop).mpr ⟨hq_prime.squarefree, hsq⟩
      apply h (q * d) _ (mul_ne_zero hq_prime.ne_zero hd0) hsq'
      intro r hr
      rw [Nat.primeFactors_mul hq_prime.ne_zero hd0, Finset.mem_union] at hr
      rcases hr with hr | hr
      · have hrm := Nat.mem_primeFactors.mp hr
        have heq := (Nat.prime_dvd_prime_iff_eq hrm.1 hq_prime).mp hrm.2.1
        subst heq; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem q (hd r hr)
    cases sign <;> simp only [sieveAbs] <;> split_ifs
    · exact add_le_add (ih false D f₁ f₂ h1 hqs_prime hqs_nd)
        (ih true (D / q) _ _ h2 hqs_prime hqs_nd)
    · exact le_rfl
    · exact add_le_add (ih true D f₁ f₂ h1 hqs_prime hqs_nd)
        (ih false (D / q) _ _ h2 hqs_prime hqs_nd)
    · exact ih true D f₁ f₂ h1 hqs_prime hqs_nd

private lemma sieveSum_indicator (ps : List ℕ) (bad : ℕ → Prop) [DecidablePred bad] :
    let ind : ℕ → ℝ := fun d => if ∀ q ∈ d.primeFactors, bad q then 1 else 0
    (∀ p ∈ ps, p.Prime) → ps.Nodup →
    (∀ D : ℝ, (if ∀ p ∈ ps, ¬ bad p then (1 : ℝ) else 0) ≤ sieveSum true D ps ind) ∧
    (∀ D : ℝ, sieveSum false D ps ind ≤ (if ∀ p ∈ ps, ¬ bad p then (1 : ℝ) else 0)) := by
  intro ind hprime hnd
  induction ps with
  | nil =>
    constructor <;> intro D <;>
      simp only [sieveSum, ind, Nat.primeFactors_one, Finset.notMem_empty,
        List.not_mem_nil, IsEmpty.forall_iff, forall_const, ↓reduceIte, le_refl]
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih_pos, ih_neg⟩ := ih hps_prime hps_nd
    have hshift : ∀ (sign : Bool) (D : ℝ),
        sieveSum sign D ps (fun d => ind (p * d)) =
          if bad p then sieveSum sign D ps ind else 0 := by
      intro sign D
      split_ifs with hbp
      · apply sieveSum_congr_primes sign D ps _ _ _ hps_prime hps_nd
        intro d _ hd0 _
        simp only [ind, Nat.primeFactors_mul hp.ne_zero hd0, Finset.mem_union]
        have hiff : (∀ q, q ∈ p.primeFactors ∨ q ∈ d.primeFactors → bad q) ↔
            (∀ q ∈ d.primeFactors, bad q) := by
          constructor
          · intro h q hq; exact h q (Or.inr hq)
          · rintro h q (hq | hq)
            · have hqm := Nat.mem_primeFactors.mp hq
              have heq := (Nat.prime_dvd_prime_iff_eq hqm.1 hp).mp hqm.2.1
              subst heq; exact hbp
            · exact h q hq
        rw [if_congr hiff rfl rfl]
      · rw [← sieveSum_zero sign D ps]
        apply sieveSum_congr_primes sign D ps _ _ _ hps_prime hps_nd
        intro d _ hd0 _
        simp only [ind]
        rw [if_neg]
        intro h
        exact hbp (h p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p d, mul_ne_zero hp.ne_zero hd0⟩))
    constructor
    · intro D
      simp only [sieveSum, hshift]
      by_cases hbp : bad p
      · have hlhs : (if ∀ q ∈ p :: ps, ¬ bad q then (1 : ℝ) else 0) = 0 := by
          rw [if_neg]; intro h; exact h p (List.mem_cons_self ..) hbp
        rw [hlhs, if_pos hbp]
        by_cases hc : (p : ℝ) ^ 4 ≤ D
        · rw [if_pos hc]; linarith [ih_pos D, ih_neg (D / p)]
        · rw [if_neg hc]
          have hnn : (0 : ℝ) ≤ if ∀ q ∈ ps, ¬ bad q then 1 else 0 := by split_ifs <;> norm_num
          linarith [ih_pos D]
      · have heq : (∀ q ∈ p :: ps, ¬ bad q) ↔ (∀ q ∈ ps, ¬ bad q) := by simp [hbp]
        rw [if_neg hbp, if_congr heq rfl rfl]
        by_cases hc : (p : ℝ) ^ 4 ≤ D
        · rw [if_pos hc, sub_zero]; exact ih_pos D
        · rw [if_neg hc]; exact ih_pos D
    · intro D
      simp only [sieveSum, hshift]
      by_cases hbp : bad p
      · have hrhs : (if ∀ q ∈ p :: ps, ¬ bad q then (1 : ℝ) else 0) = 0 := by
          rw [if_neg]; intro h; exact h p (List.mem_cons_self ..) hbp
        rw [hrhs, if_pos hbp]
        by_cases hc : (p : ℝ) ^ 3 ≤ D
        · rw [if_pos hc]; linarith [ih_neg D, ih_pos (D / p)]
        · rw [if_neg hc]
      · have heq : (∀ q ∈ p :: ps, ¬ bad q) ↔ (∀ q ∈ ps, ¬ bad q) := by simp [hbp]
        rw [if_neg hbp, if_congr heq rfl rfl]
        by_cases hc : (p : ℝ) ^ 3 ≤ D
        · rw [if_pos hc, sub_zero]; exact ih_neg D
        · rw [if_neg hc]; split_ifs <;> norm_num

private lemma mem_sieveSupp_props (sign : Bool) (D : ℝ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hD : 1 ≤ D) :
    ∀ d ∈ sieveSupp sign D ps,
      1 ≤ d ∧ (d : ℝ) ≤ D ∧ ∀ q ∈ d.primeFactors, q ∈ ps := by
  induction ps generalizing sign D with
  | nil =>
    intro d hd
    simp only [sieveSupp, Finset.mem_singleton] at hd
    subst hd
    exact ⟨le_rfl, by simpa using hD, by simp⟩
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨_, hps_nd⟩ := List.nodup_cons.mp hnd
    intro d hd
    cases sign <;> simp only [sieveSupp] at hd <;> split_ifs at hd with hcut
    · rcases Finset.mem_union.mp hd with hd1 | hd2
      · obtain ⟨h1, h2, h3⟩ := ih false D hps_prime hps_nd hD d hd1
        exact ⟨h1, h2, fun q hq => List.mem_cons_of_mem p (h3 q hq)⟩
      · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd2
        have hDp : 1 ≤ D / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]
          have : (p : ℝ) ≤ (p : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        obtain ⟨h1, h2, h3⟩ := ih true (D / (p : ℝ)) hps_prime hps_nd hDp d' hd'
        refine ⟨Nat.mul_pos hp.pos h1, ?_, ?_⟩
        · push_cast
          exact (mul_le_mul_of_nonneg_left h2 hp_pos.le).trans (by rw [mul_div_cancel₀ _ hp_pos.ne'])
        · intro q hq
          rw [Nat.primeFactors_mul hp.ne_zero (by omega), Finset.mem_union] at hq
          rcases hq with hq | hq
          · have hqm := Nat.mem_primeFactors.mp hq
            have heq := (Nat.prime_dvd_prime_iff_eq hqm.1 hp).mp hqm.2.1
            subst heq; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem p (h3 q hq)
    · simp at hd
    · rcases Finset.mem_union.mp hd with hd1 | hd2
      · obtain ⟨h1, h2, h3⟩ := ih true D hps_prime hps_nd hD d hd1
        exact ⟨h1, h2, fun q hq => List.mem_cons_of_mem p (h3 q hq)⟩
      · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd2
        have hDp : 1 ≤ D / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]
          have : (p : ℝ) ≤ (p : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        obtain ⟨h1, h2, h3⟩ := ih false (D / (p : ℝ)) hps_prime hps_nd hDp d' hd'
        refine ⟨Nat.mul_pos hp.pos h1, ?_, ?_⟩
        · push_cast
          exact (mul_le_mul_of_nonneg_left h2 hp_pos.le).trans (by rw [mul_div_cancel₀ _ hp_pos.ne'])
        · intro q hq
          rw [Nat.primeFactors_mul hp.ne_zero (by omega), Finset.mem_union] at hq
          rcases hq with hq | hq
          · have hqm := Nat.mem_primeFactors.mp hq
            have heq := (Nat.prime_dvd_prime_iff_eq hqm.1 hp).mp hqm.2.1
            subst heq; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem p (h3 q hq)
    · obtain ⟨h1, h2, h3⟩ := ih true D hps_prime hps_nd hD d hd
      exact ⟨h1, h2, fun q hq => List.mem_cons_of_mem p (h3 q hq)⟩

private lemma sieveAbs_one_eq_card (sign : Bool) (D : ℝ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hD : 1 ≤ D) :
    sieveAbs sign D ps (fun _ => 1) = ((sieveSupp sign D ps).card : ℝ) := by
  induction ps generalizing sign D with
  | nil => simp [sieveAbs, sieveSupp]
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    have hdisj : ∀ (s1 s2 : Bool) (D2 : ℝ), 1 ≤ D2 →
        Disjoint (sieveSupp s1 D ps) ((sieveSupp s2 D2 ps).image (p * ·)) := by
      intro s1 s2 D2 hD2
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
      obtain ⟨hxpos, _, hxpf⟩ := mem_sieveSupp_props s1 D ps hps_prime hps_nd hD (p * y) hx1
      exact hp_not (hxpf p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p y, by omega⟩))
    have hinj : Function.Injective (p * ·) := mul_right_injective₀ hp.ne_zero
    cases sign <;> simp only [sieveAbs, sieveSupp] <;> split_ifs with hcut
    · have hDp : 1 ≤ D / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have : (p : ℝ) ≤ (p : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        linarith
      rw [Finset.card_union_of_disjoint (hdisj false true (D / p) hDp),
        Finset.card_image_of_injective _ hinj, Nat.cast_add,
        ih false D hps_prime hps_nd hD, ih true (D / p) hps_prime hps_nd hDp]
    · simp
    · have hDp : 1 ≤ D / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have : (p : ℝ) ≤ (p : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        linarith
      rw [Finset.card_union_of_disjoint (hdisj true false (D / p) hDp),
        Finset.card_image_of_injective _ hinj, Nat.cast_add,
        ih true D hps_prime hps_nd hD, ih false (D / p) hps_prime hps_nd hDp]
    · exact ih true D hps_prime hps_nd hD

private lemma sieveAbs_one_le (sign : Bool) (D : ℝ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hD : 1 ≤ D) :
    sieveAbs sign D ps (fun _ => 1) ≤ D := by
  rw [sieveAbs_one_eq_card sign D ps hprime hnd hD]
  have hsub : sieveSupp sign D ps ⊆ Finset.Icc 1 ⌊D⌋₊ := by
    intro d hd
    obtain ⟨h1, h2, _⟩ := mem_sieveSupp_props sign D ps hprime hnd hD d hd
    exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  have hcard : (sieveSupp sign D ps).card ≤ ⌊D⌋₊ := by
    calc (sieveSupp sign D ps).card ≤ (Finset.Icc 1 ⌊D⌋₊).card := Finset.card_le_card hsub
      _ = ⌊D⌋₊ := by simp
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))

/- Section 3: Main Term Bound with Phi(s) = 20 * exp(-s) -/

private noncomputable def prodV (ps : List ℕ) : ℝ :=
  (ps.map (fun p => 1 - 1 / (p : ℝ))).prod

private noncomputable def invNat (d : ℕ) : ℝ := 1 / (d : ℝ)

private noncomputable def Phi (s : ℝ) : ℝ := 20 * Real.exp (-s)

private lemma prodV_nil : prodV [] = 1 := rfl

private lemma prodV_cons (p : ℕ) (ps : List ℕ) :
    prodV (p :: ps) = (1 - 1 / (p : ℝ)) * prodV ps := rfl

private lemma prodV_append (l₁ l₂ : List ℕ) :
    prodV (l₁ ++ l₂) = prodV l₁ * prodV l₂ := by
  simp [prodV]

private lemma prodV_pos (ps : List ℕ) (h : ∀ p ∈ ps, 2 ≤ p) : 0 < prodV ps := by
  induction ps with
  | nil => simp [prodV]
  | cons p ps ih =>
    rw [prodV_cons]
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast h p (List.mem_cons_self ..)
    have h1 : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    exact mul_pos h1 (ih fun q hq => h q (List.mem_cons_of_mem p hq))

private lemma prodV_eq_finset_prod (ps : List ℕ) (hnd : ps.Nodup) :
    prodV ps = ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ)) := by
  induction ps with
  | nil => simp [prodV]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hnd
    rw [prodV_cons, List.toFinset_cons, Finset.prod_insert (by simpa using hp), ih hps]

private lemma sieveSum_invNat_shift (sign : Bool) (D : ℝ) (p : ℕ) (ps : List ℕ) :
    sieveSum sign D ps (fun d => invNat (p * d)) = (1 / (p : ℝ)) * sieveSum sign D ps invNat := by
  rw [← sieveSum_smul]
  congr 1
  ext d
  unfold invNat
  push_cast
  ring

private noncomputable def sumTail : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | p :: qs, F => sumTail qs F + (1 / (p : ℝ)) * prodV qs * F p

private lemma sumTail_append_le (hi lo : List ℕ) (F : ℕ → ℝ) (M : ℝ)
    (hgt : ∀ p ∈ hi ++ lo, 2 ≤ p) (hF : ∀ p ∈ hi, F p ≤ M) :
    sumTail (hi ++ lo) F ≤ sumTail lo F + (prodV lo - prodV (hi ++ lo)) * M := by
  induction hi with
  | nil => simp
  | cons p qs ih =>
    have hqs : ∀ q ∈ qs ++ lo, 2 ≤ q := fun q hq => hgt q (List.mem_cons_of_mem p hq)
    have hF' : ∀ q ∈ qs, F q ≤ M := fun q hq => hF q (List.mem_cons_of_mem p hq)
    have hih := ih hqs hF'
    have hFp : F p ≤ M := hF p (List.mem_cons_self ..)
    have hV_pos : 0 < prodV (qs ++ lo) := prodV_pos (qs ++ lo) hqs
    have hp_nn : 0 ≤ 1 / (p : ℝ) := by positivity
    have hstep : prodV (qs ++ lo) - prodV (p :: (qs ++ lo)) =
        (1 / (p : ℝ)) * prodV (qs ++ lo) := by
      rw [prodV_cons]; ring
    have hmul : (1 / (p : ℝ)) * prodV (qs ++ lo) * F p ≤
        (prodV (qs ++ lo) - prodV (p :: (qs ++ lo))) * M := by
      rw [hstep]
      exact mul_le_mul_of_nonneg_left hFp (mul_nonneg hp_nn hV_pos.le)
    simp only [List.cons_append, sumTail]
    linarith

private lemma buchstab_pos_le (D : ℝ) (ps : List ℕ) (F : ℕ → ℝ)
    (hstep : ∀ (hi : List ℕ) (p : ℕ) (qs : List ℕ), ps = hi ++ p :: qs →
      (if (p : ℝ) ^ 4 ≤ D then prodV qs - sieveSum false (D / (p : ℝ)) qs invNat
        else prodV qs) ≤ prodV qs * F p) :
    sieveSum true D ps invNat - prodV ps ≤ sumTail ps F := by
  induction ps with
  | nil => simp [sieveSum, prodV, invNat, sumTail]
  | cons p qs ih =>
    have hih := ih (fun hi r rs heq => hstep (p :: hi) r rs (by simp [heq]))
    have hp_step := hstep [] p qs rfl
    simp only [sieveSum, prodV_cons, sumTail, sieveSum_invNat_shift]
    have hp_nn : 0 ≤ 1 / (p : ℝ) := by positivity
    split_ifs at hp_step ⊢
    · nlinarith
    · nlinarith

private lemma buchstab_neg_le (D : ℝ) (ps : List ℕ) (F : ℕ → ℝ)
    (hcut : ∀ p ∈ ps, (p : ℝ) ^ 3 ≤ D)
    (hstep : ∀ (hi : List ℕ) (p : ℕ) (qs : List ℕ), ps = hi ++ p :: qs →
      sieveSum true (D / (p : ℝ)) qs invNat - prodV qs ≤ prodV qs * F p) :
    prodV ps - sieveSum false D ps invNat ≤ sumTail ps F := by
  induction ps with
  | nil => simp [sieveSum, prodV, invNat, sumTail]
  | cons p qs ih =>
    have hih := ih (fun q hq => hcut q (List.mem_cons_of_mem p hq))
      (fun hi r rs heq => hstep (p :: hi) r rs (by simp [heq]))
    have hp_step := hstep [] p qs rfl
    have hpcut : (p : ℝ) ^ 3 ≤ D := hcut p (List.mem_cons_self ..)
    simp only [sieveSum, hpcut, ↓reduceIte, prodV_cons, sumTail, sieveSum_invNat_shift]
    have hp_nn : 0 ≤ 1 / (p : ℝ) := by positivity
    nlinarith

private lemma pairwise_gt_nodup {ps : List ℕ} (h : ps.Pairwise (· > ·)) : ps.Nodup :=
  h.imp fun hab => ne_of_gt hab

private lemma list_split_desc (ps : List ℕ) (hdesc : ps.Pairwise (· > ·)) (x : ℝ) :
    ps = ps.filter (fun p : ℕ => decide (x < (p : ℝ))) ++
      ps.filter (fun p : ℕ => decide ((p : ℝ) ≤ x)) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp_gt, hps_desc⟩ := List.pairwise_cons.mp hdesc
    by_cases hpx : x < (p : ℝ)
    · have hnot : ¬ (p : ℝ) ≤ x := not_le_of_gt hpx
      simp only [List.filter_cons, decide_eq_true hpx, decide_eq_false hnot, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      congr 1
      exact ih hps_desc
    · have hle : (p : ℝ) ≤ x := le_of_not_gt hpx
      have hhi_nil : ps.filter (fun q : ℕ => decide (x < (q : ℝ))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        have hqp : (q : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt q hq
        simp [not_lt_of_ge (hqp.le.trans hle)]
      have hlo_all : ps.filter (fun q : ℕ => decide ((q : ℝ) ≤ x)) = ps := by
        rw [List.filter_eq_self]
        intro q hq
        have hqp : (q : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt q hq
        simp [hqp.le.trans hle]
      simp [decide_eq_false hpx, decide_eq_true hle, hhi_nil, hlo_all]

private lemma abel_sum_identity (S G : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, (S (i + 1) - S i) * G i =
      -S 0 * G 0 + (∑ i ∈ Finset.Ico 1 N, S i * (G (i - 1) - G i)) + S N * G (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
    ring
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hk]
    simp only [Nat.add_sub_cancel]
    ring

private lemma prodV_ratio_thresh {W : ℕ} (hW3 : 3 ≤ W) (hlogW : (2770 : ℝ) ≤ Real.log (W : ℝ))
    (ps : List ℕ) (hdesc : ps.Pairwise (· > ·))
    (hps : ∀ p ∈ ps, p.Prime ∧ W < p)
    {z D t : ℝ} (hz : (W : ℝ) < z) (_hD : 0 < D) (hpz : ∀ p ∈ ps, (p : ℝ) ≤ z)
    (hs_pos : 0 < Real.log D / Real.log z) (ht : Real.log D / Real.log z ≤ t) :
    let x := Real.exp (Real.log D / t)
    prodV (ps.filter (fun p : ℕ => decide ((p : ℝ) ≤ x))) ≤
      (101 / 100 : ℝ) * (t / (Real.log D / Real.log z)) * prodV ps := by
  intro x
  set s := Real.log D / Real.log z
  have hW_pos : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hlogW_pos : 0 < Real.log (W : ℝ) := by linarith
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogW_pos (Real.log_le_log hW_pos hz.le)
  have hlogD_pos : 0 < Real.log D := (div_pos_iff_of_pos_right hlogz_pos).mp hs_pos
  have ht_pos : 0 < t := lt_of_lt_of_le hs_pos ht
  have hsplit := list_split_desc ps hdesc x
  set hi := ps.filter (fun p : ℕ => decide (x < (p : ℝ)))
  set lo := ps.filter (fun p : ℕ => decide ((p : ℝ) ≤ x))
  have hVeq : prodV ps = prodV hi * prodV lo := by
    conv_lhs => rw [hsplit]
    exact prodV_append hi lo
  have hhi_nd : hi.Nodup := (pairwise_gt_nodup hdesc).filter _
  have hhi_gt2 : ∀ p ∈ hi, 2 ≤ p := fun p hp => (hps p (List.mem_of_mem_filter hp)).1.two_le
  have hhi_pos : 0 < prodV hi := prodV_pos hi hhi_gt2
  have hlo_gt2 : ∀ p ∈ lo, 2 ≤ p := fun p hp => (hps p (List.mem_of_mem_filter hp)).1.two_le
  have hlo_pos : 0 < prodV lo := prodV_pos lo hlo_gt2
  have hinv_eq : (prodV hi)⁻¹ = ∏ p ∈ hi.toFinset, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [prodV_eq_finset_prod hi hhi_nd, Finset.prod_inv_distrib]
  have hbound_inv : (prodV hi)⁻¹ ≤ (101 / 100 : ℝ) * (t / s) := by
    rw [hinv_eq]
    by_cases hWx : (W : ℝ) ≤ x
    · have hxz : x ≤ z := by
        rw [show z = Real.exp (Real.log z) from (Real.exp_log (lt_trans hW_pos hz)).symm]
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ ht_pos]
        have : Real.log D = s * Real.log z := (div_eq_iff hlogz_pos.ne').mp rfl
        nlinarith
      have hS : ∀ p ∈ hi.toFinset, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ z := by
        intro p hp
        have hm := List.mem_toFinset.mp hp
        have hps_m := List.mem_of_mem_filter hm
        have hxp : x < (p : ℝ) := of_decide_eq_true (List.mem_filter.mp hm).2
        exact ⟨(hps p hps_m).1, hxp, hpz p hps_m⟩
      have hM := prod_inv_one_sub_le_real hW3 hlogW hWx hxz hi.toFinset hS
      have hratio : Real.log z / Real.log x = t / s := by
        rw [Real.log_exp]
        have hs_def : s = Real.log D / Real.log z := rfl
        rw [hs_def]
        field_simp [hlogD_pos.ne', hlogz_pos.ne', ht_pos.ne']
      rwa [hratio] at hM
    · push Not at hWx
      have hS : ∀ p ∈ hi.toFinset, p.Prime ∧ (W : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ z := by
        intro p hp
        have hm := List.mem_toFinset.mp hp
        have hps_m := List.mem_of_mem_filter hm
        exact ⟨(hps p hps_m).1, by exact_mod_cast (hps p hps_m).2, hpz p hps_m⟩
      have hM := prod_inv_one_sub_le_real hW3 hlogW le_rfl hz.le hi.toFinset hS
      have hlogx_lt : Real.log D / t < Real.log (W : ℝ) := by
        rw [← Real.log_exp (Real.log D / t)]
        exact Real.log_lt_log (Real.exp_pos _) hWx
      have hratio : Real.log z / Real.log (W : ℝ) ≤ t / s := by
        have h1 : Real.log z / Real.log (W : ℝ) ≤ Real.log z / (Real.log D / t) :=
          div_le_div_of_nonneg_left hlogz_pos.le (div_pos hlogD_pos ht_pos) hlogx_lt.le
        have h2 : Real.log z / (Real.log D / t) = t / s := by
          have hs_def : s = Real.log D / Real.log z := rfl
          rw [hs_def]
          field_simp [hlogD_pos.ne', hlogz_pos.ne', ht_pos.ne']
        linarith
      exact hM.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
  rw [hVeq]
  have h1 := mul_le_mul_of_nonneg_right hbound_inv hhi_pos.le
  rw [inv_mul_cancel₀ hhi_pos.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hlo_pos.le
  linarith

private lemma sumTail_phi_le {W : ℕ} (hW3 : 3 ≤ W) (hlogW : (2770 : ℝ) ≤ Real.log (W : ℝ))
    (ps : List ℕ) (hdesc : ps.Pairwise (· > ·))
    (hps : ∀ p ∈ ps, p.Prime ∧ W < p)
    {z D : ℝ} (hz : (W : ℝ) < z) (hD : 0 < D) (hpz : ∀ p ∈ ps, (p : ℝ) ≤ z)
    (hs : 3 ≤ Real.log D / Real.log z) :
    sumTail ps (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) ≤
      prodV ps * Phi (Real.log D / Real.log z - 1) *
        (1 / 100 + (101 / 100 / (Real.log D / Real.log z)) * (51 / 50)) := by
  set s := Real.log D / Real.log z
  set h : ℝ := 1 / 50
  have hW_pos : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hlogW_pos : 0 < Real.log (W : ℝ) := by linarith
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogW_pos (Real.log_le_log hW_pos hz.le)
  have hs_pos : 0 < s := by linarith
  have hlogD_pos : 0 < Real.log D := (div_pos_iff_of_pos_right hlogz_pos).mp hs_pos
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((Real.log D / Real.log (W : ℝ)) / h)
  let N := N0 + 1
  have hN1 : 1 ≤ N := by omega
  let t : ℕ → ℝ := fun i => s + (i : ℝ) * h
  let x : ℕ → ℝ := fun i => Real.exp (Real.log D / t i)
  let lo : ℕ → List ℕ := fun i => ps.filter (fun p : ℕ => decide ((p : ℝ) ≤ x i))
  let S : ℕ → ℝ := fun i => prodV (lo i)
  let G : ℕ → ℝ := fun i => Phi (t i - 1)
  have ht_ge : ∀ i : ℕ, s ≤ t i := fun i => by
    dsimp only [t, h]
    have : (0 : ℝ) ≤ (i : ℝ) * (1 / 50) := by positivity
    linarith
  have hx0 : x 0 = z := by
    simp only [x, t, Nat.cast_zero, zero_mul, add_zero]
    have hdiv : Real.log D / s = Real.log z := by
      have hs_def : s = Real.log D / Real.log z := rfl
      rw [hs_def]
      field_simp [hlogD_pos.ne', hlogz_pos.ne']
    rw [hdiv, Real.exp_log (lt_trans hW_pos hz)]
  have hlo0 : lo 0 = ps := by
    dsimp only [lo]
    rw [hx0, List.filter_eq_self]
    intro p hp
    simp [hpz p hp]
  have hxN : x N ≤ (W : ℝ) := by
    rw [show (W : ℝ) = Real.exp (Real.log (W : ℝ)) from (Real.exp_log hW_pos).symm]
    apply Real.exp_le_exp.mpr
    have htN_pos : 0 < t N := lt_of_lt_of_le hs_pos (ht_ge N)
    rw [div_le_iff₀ htN_pos]
    have h1 : Real.log D / Real.log (W : ℝ) < (N : ℝ) * h := by
      have hN0' : (N0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : N0 < N)
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < h)).mp hN0
      nlinarith
    have h2 : Real.log D / Real.log (W : ℝ) ≤ t N := by
      dsimp only [t]; linarith
    have := (div_le_iff₀ hlogW_pos).mp h2
    linarith
  have hloN : lo N = [] := by
    dsimp only [lo]
    rw [List.filter_eq_nil_iff]
    intro p hp
    have hWp : (W : ℝ) < (p : ℝ) := by exact_mod_cast (hps p hp).2
    simp [not_le_of_gt (lt_of_le_of_lt hxN hWp)]
  have hstep_sum : ∀ i : ℕ,
      sumTail (lo i) (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) ≤
        sumTail (lo (i + 1)) (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) +
          (S (i + 1) - S i) * G i := by
    intro i
    have hlo_desc : (lo i).Pairwise (· > ·) := hdesc.filter _
    have hsp := list_split_desc (lo i) hlo_desc (x (i + 1))
    set hi_i := (lo i).filter (fun p : ℕ => decide (x (i + 1) < (p : ℝ)))
    set lo_i1 := (lo i).filter (fun p : ℕ => decide ((p : ℝ) ≤ x (i + 1)))
    have hxi_anti : x (i + 1) ≤ x i := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_left hlogD_pos.le (lt_of_lt_of_le hs_pos (ht_ge i))
      dsimp only [t, h]; push_cast; linarith
    have hlo_eq : lo_i1 = lo (i + 1) := by
      dsimp only [lo_i1, lo]
      rw [List.filter_filter]
      refine List.filter_congr fun p _ => ?_
      by_cases h1 : (p : ℝ) ≤ x (i + 1)
      · simp [h1, h1.trans hxi_anti]
      · simp [h1]
    rw [hlo_eq] at hsp
    have hgt2 : ∀ p ∈ hi_i ++ lo (i + 1), 2 ≤ p := by
      intro p hp
      rw [← hsp] at hp
      exact (hps p (List.mem_of_mem_filter hp)).1.two_le
    have hF : ∀ p ∈ hi_i, Phi (Real.log D / Real.log (p : ℝ) - 1) ≤ G i := by
      intro p hp
      have hp_lo : p ∈ lo i := List.mem_of_mem_filter hp
      have hp_ps : p ∈ ps := List.mem_of_mem_filter hp_lo
      have hpx : (p : ℝ) ≤ x i := of_decide_eq_true (List.mem_filter.mp hp_lo).2
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hps p hp_ps).1.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        lt_of_lt_of_le hlogW_pos (Real.log_le_log hW_pos (by exact_mod_cast (hps p hp_ps).2.le))
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log D / t i := by
        rw [← Real.log_exp (Real.log D / t i)]
        exact Real.log_le_log hp_pos hpx
      have hti_le : t i ≤ Real.log D / Real.log (p : ℝ) := by
        rw [le_div_iff₀ hlogp_pos]
        have := (le_div_iff₀ (lt_of_lt_of_le hs_pos (ht_ge i))).mp hlogp_le
        linarith
      unfold G Phi
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have hst := sumTail_append_le hi_i (lo (i + 1))
      (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) (G i) hgt2 hF
    rw [← hsp] at hst
    exact hst
  have htel_tail : sumTail ps (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) ≤
      ∑ i ∈ Finset.range N, (S (i + 1) - S i) * G i := by
    have hsum := Finset.sum_le_sum (s := Finset.range N) (fun i _ => hstep_sum i)
    rw [Finset.sum_add_distrib] at hsum
    have hdiff : ∑ i ∈ Finset.range N,
        (sumTail (lo i) (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) -
          sumTail (lo (i + 1)) (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1))) =
        sumTail (lo 0) (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) -
          sumTail (lo N) (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) := by
      clear hsum hstep_sum
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [hlo0, hloN] at hdiff
    simp only [sumTail, sub_zero] at hdiff
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hS0 : S 0 = prodV ps := by simp only [S, hlo0]
  have hS_bound : ∀ i : ℕ, S i ≤ (101 / 100 : ℝ) * (t i / s) * S 0 := by
    intro i
    rw [hS0]
    exact prodV_ratio_thresh hW3 hlogW ps hdesc hps hz hD hpz hs_pos (ht_ge i)
  have hG_anti : ∀ i : ℕ, 1 ≤ i → 0 ≤ G (i - 1) - G i := by
    intro i hi
    unfold G Phi
    have hle : t (i - 1) ≤ t i := by
      dsimp only [t, h]
      have : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.sub_le i 1
      nlinarith
    have := Real.exp_le_exp.mpr (show -(t i - 1) ≤ -(t (i - 1) - 1) by linarith)
    linarith
  have hG_nn : ∀ i : ℕ, 0 ≤ G i := fun i => by unfold G Phi; positivity
  have hS0_pos : 0 < S 0 := by
    rw [hS0]
    exact prodV_pos ps fun p hp => (hps p hp).1.two_le
  have habel1 := abel_sum_identity S G N hN1
  have habel2 := abel_sum_identity t G N hN1
  have hmid_le : ∑ i ∈ Finset.Ico 1 N, S i * (G (i - 1) - G i) ≤
      ((101 / 100 : ℝ) * S 0 / s) * ∑ i ∈ Finset.Ico 1 N, t i * (G (i - 1) - G i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have h1 := mul_le_mul_of_nonneg_right (hS_bound i) (hG_anti i hi1)
    have hrew : (101 / 100 : ℝ) * (t i / s) * S 0 * (G (i - 1) - G i) =
        ((101 / 100 : ℝ) * S 0 / s) * (t i * (G (i - 1) - G i)) := by ring
    linarith
  have hlast_le : S N * G (N - 1) ≤ ((101 / 100 : ℝ) * S 0 / s) * (t N * G (N - 1)) := by
    have h1 := mul_le_mul_of_nonneg_right (hS_bound N) (hG_nn (N - 1))
    have hrew : (101 / 100 : ℝ) * (t N / s) * S 0 * G (N - 1) =
        ((101 / 100 : ℝ) * S 0 / s) * (t N * G (N - 1)) := by ring
    linarith
  have ht_diff : ∀ i : ℕ, t (i + 1) - t i = h := by
    intro i; dsimp only [t]; push_cast; ring
  have habel_t : (∑ i ∈ Finset.Ico 1 N, t i * (G (i - 1) - G i)) + t N * G (N - 1) =
      s * G 0 + h * ∑ i ∈ Finset.range N, G i := by
    have ht0 : t 0 = s := by simp [t]
    have hsum_t : ∑ i ∈ Finset.range N, (t (i + 1) - t i) * G i = h * ∑ i ∈ Finset.range N, G i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [ht_diff i]
    rw [hsum_t, ht0] at habel2
    linarith
  have hgeom : h * ∑ i ∈ Finset.range N, G i ≤ (51 / 50 : ℝ) * G 0 := by
    have hGi : ∀ i : ℕ, G i = G 0 * (Real.exp (-h)) ^ i := by
      intro i
      unfold G Phi
      dsimp only [t]
      rw [← Real.exp_nat_mul]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hsum_G : ∑ i ∈ Finset.range N, G i = G 0 * ∑ i ∈ Finset.range N, (Real.exp (-h)) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hGi i
    rw [hsum_G]
    set r := Real.exp (-h)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num [h]
    have hr_ne1 : r ≠ 1 := ne_of_lt hr_lt1
    have hgs : ∑ i ∈ Finset.range N, r ^ i = (1 - r ^ N) / (1 - r) := by
      have := geom_sum_eq hr_ne1 N
      rw [this]
      have hsub1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne1
      have hsub2 : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne1.symm
      field_simp
      ring
    have hgs_le : ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
      rw [hgs]
      apply div_le_div_of_nonneg_right _ (by linarith)
      have : 0 ≤ r ^ N := pow_nonneg hr_pos.le N
      linarith
    have h1r : h / (1 + h) ≤ 1 - r := by
      have hexp : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
      have hinv : r ≤ 1 / (1 + h) := by
        dsimp only [r]
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num [h]) hexp
      have hrew : 1 - 1 / (1 + h) = h / (1 + h) := by norm_num [h]
      linarith
    have hquot : h / (1 - r) ≤ 51 / 50 := by
      rw [div_le_iff₀ (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left h1r (by norm_num : (0 : ℝ) ≤ 51 / 50)
      have h51 : (51 / 50 : ℝ) * (h / (1 + h)) = h := by norm_num [h]
      linarith
    have hfinal : h * (G 0 * ∑ i ∈ Finset.range N, r ^ i) ≤ (h / (1 - r)) * G 0 := by
      have hmul := mul_le_mul_of_nonneg_left hgs_le (mul_nonneg (by norm_num [h] : 0 ≤ h) (hG_nn 0))
      have hrew1 : h * G 0 * (1 / (1 - r)) = (h / (1 - r)) * G 0 := by ring
      have hrew2 : h * (G 0 * ∑ i ∈ Finset.range N, r ^ i) = h * G 0 * ∑ i ∈ Finset.range N, r ^ i := by ring
      linarith
    exact hfinal.trans (mul_le_mul_of_nonneg_right hquot (hG_nn 0))
  have hG0_eq : G 0 = Phi (s - 1) := by simp [G, t]
  have hcomb : ∑ i ∈ Finset.range N, (S (i + 1) - S i) * G i ≤
      -S 0 * G 0 + ((101 / 100 : ℝ) * S 0 / s) * (s * G 0 + (51 / 50 : ℝ) * G 0) := by
    rw [habel1]
    have h1 : (∑ i ∈ Finset.Ico 1 N, S i * (G (i - 1) - G i)) + S N * G (N - 1) ≤
        ((101 / 100 : ℝ) * S 0 / s) * (s * G 0 + h * ∑ i ∈ Finset.range N, G i) := by
      rw [← habel_t, mul_add]
      linarith
    have h2 : ((101 / 100 : ℝ) * S 0 / s) * (s * G 0 + h * ∑ i ∈ Finset.range N, G i) ≤
        ((101 / 100 : ℝ) * S 0 / s) * (s * G 0 + (51 / 50 : ℝ) * G 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have halg : -S 0 * G 0 + ((101 / 100 : ℝ) * S 0 / s) * (s * G 0 + (51 / 50 : ℝ) * G 0) =
      prodV ps * Phi (s - 1) * (1 / 100 + (101 / 100 / s) * (51 / 50)) := by
    rw [hS0, hG0_eq]
    field_simp [hs_pos.ne']
    ring
  linarith [htel_tail, hcomb, halg]

private lemma phi_three_le_one : Phi 3 ≤ 1 := by
  unfold Phi
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 3), one_mul]
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  have hpow : (2.718 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
    pow_le_pow_left₀ (by norm_num) he.le 3
  norm_num at hpow ⊢
  linarith

private lemma phi_fifteen_fourths_le_half : Phi (15 / 4) ≤ 1 / 2 := by
  unfold Phi
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  have h4 : (1.284 : ℝ) ≤ Real.exp (1 / 4) := by
    by_contra hlt
    push Not at hlt
    have hpow : Real.exp (1 / 4) ^ 4 < (1.284 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
    have he1 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he1] at hpow
    have := Real.exp_one_gt_d9
    norm_num at hpow ⊢
    linarith
  have h15 : Real.exp (15 / 4) = Real.exp (1 / 4) ^ 15 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h15]
  have hpow15 : (1.284 : ℝ) ^ 15 ≤ Real.exp (1 / 4) ^ 15 :=
    pow_le_pow_left₀ (by norm_num) h4 15
  norm_num at hpow15 ⊢
  linarith

private lemma exp_one_eighth_le : Real.exp (1 / 8 : ℝ) ≤ 1.1335 := by
  by_contra hgt
  push Not at hgt
  have hpow : (1.1335 : ℝ) ^ 8 < Real.exp (1 / 8) ^ 8 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  have he1 : Real.exp (1 / 8) ^ 8 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he1] at hpow
  have := Real.exp_one_lt_d9
  norm_num at hpow ⊢
  linarith

private lemma grid_step_bound {s u v : ℝ} {k : ℕ}
    (hu : 0 < u) (hsu : u ≤ s) (hsv : s ≤ v) (hvk : v = (k : ℝ) / 8)
    (hnum : ((257 / 50 : ℝ) / u - 1) * (1.1335 : ℝ) ^ k ≤ 20) :
    (257 / 50 : ℝ) / s - 1 ≤ Phi s := by
  unfold Phi
  rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos s)]
  have h1 : (257 / 50 : ℝ) / s - 1 ≤ (257 / 50 : ℝ) / u - 1 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 257 / 50) hu hsu
    linarith
  have h2 : Real.exp s ≤ (1.1335 : ℝ) ^ k := by
    calc Real.exp s ≤ Real.exp v := Real.exp_le_exp.mpr hsv
      _ = Real.exp ((k : ℝ) * (1 / 8)) := by rw [hvk]; ring_nf
      _ = Real.exp (1 / 8) ^ k := Real.exp_nat_mul (1 / 8) k
      _ ≤ (1.1335 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_eighth_le k
  by_cases hnn : 0 ≤ (257 / 50 : ℝ) / u - 1
  · calc ((257 / 50 : ℝ) / s - 1) * Real.exp s
        ≤ ((257 / 50 : ℝ) / u - 1) * Real.exp s := mul_le_mul_of_nonneg_right h1 (Real.exp_pos s).le
      _ ≤ ((257 / 50 : ℝ) / u - 1) * (1.1335 : ℝ) ^ k := mul_le_mul_of_nonneg_left h2 hnn
      _ ≤ 20 := hnum
  · have : (257 / 50 : ℝ) / s - 1 ≤ 0 := by linarith
    have : ((257 / 50 : ℝ) / s - 1) * Real.exp s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos s).le
    linarith

private lemma phi_linear_bound {s : ℝ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    (257 / 50 : ℝ) / s - 1 ≤ Phi s := by
  by_cases h1 : s ≤ 5 / 4
  · exact grid_step_bound (u := 1) (v := 5 / 4) (k := 10) (by norm_num) hs1 h1 (by norm_num) (by norm_num)
  by_cases h2 : s ≤ 3 / 2
  · exact grid_step_bound (u := 5 / 4) (v := 3 / 2) (k := 12) (by norm_num) (by linarith) h2 (by norm_num) (by norm_num)
  by_cases h3 : s ≤ 7 / 4
  · exact grid_step_bound (u := 3 / 2) (v := 7 / 4) (k := 14) (by norm_num) (by linarith) h3 (by norm_num) (by norm_num)
  by_cases h4 : s ≤ 2
  · exact grid_step_bound (u := 7 / 4) (v := 2) (k := 16) (by norm_num) (by linarith) h4 (by norm_num) (by norm_num)
  by_cases h5 : s ≤ 9 / 4
  · exact grid_step_bound (u := 2) (v := 9 / 4) (k := 18) (by norm_num) (by linarith) h5 (by norm_num) (by norm_num)
  by_cases h6 : s ≤ 5 / 2
  · exact grid_step_bound (u := 9 / 4) (v := 5 / 2) (k := 20) (by norm_num) (by linarith) h6 (by norm_num) (by norm_num)
  by_cases h7 : s ≤ 11 / 4
  · exact grid_step_bound (u := 5 / 2) (v := 11 / 4) (k := 22) (by norm_num) (by linarith) h7 (by norm_num) (by norm_num)
  by_cases h8 : s ≤ 3
  · exact grid_step_bound (u := 11 / 4) (v := 3) (k := 24) (by norm_num) (by linarith) h8 (by norm_num) (by norm_num)
  by_cases h9 : s ≤ 13 / 4
  · exact grid_step_bound (u := 3) (v := 13 / 4) (k := 26) (by norm_num) (by linarith) h9 (by norm_num) (by norm_num)
  by_cases h10 : s ≤ 7 / 2
  · exact grid_step_bound (u := 13 / 4) (v := 7 / 2) (k := 28) (by norm_num) (by linarith) h10 (by norm_num) (by norm_num)
  by_cases h11 : s ≤ 29 / 8
  · exact grid_step_bound (u := 7 / 2) (v := 29 / 8) (k := 29) (by norm_num) (by linarith) h11 (by norm_num) (by norm_num)
  by_cases h12 : s ≤ 15 / 4
  · exact grid_step_bound (u := 29 / 8) (v := 15 / 4) (k := 30) (by norm_num) (by linarith) h12 (by norm_num) (by norm_num)
  by_cases h13 : s ≤ 31 / 8
  · exact grid_step_bound (u := 15 / 4) (v := 31 / 8) (k := 31) (by norm_num) (by linarith) h13 (by norm_num) (by norm_num)
  · exact grid_step_bound (u := 31 / 8) (v := 4) (k := 32) (by norm_num) (by linarith) hs4 (by norm_num) (by norm_num)

private lemma sumTail_congr (l : List ℕ) (F₁ F₂ : ℕ → ℝ) (h : ∀ p ∈ l, F₁ p = F₂ p) :
    sumTail l F₁ = sumTail l F₂ := by
  induction l with
  | nil => rfl
  | cons p qs ih =>
    simp only [sumTail, h p (List.mem_cons_self ..),
      ih fun q hq => h q (List.mem_cons_of_mem p hq)]

private lemma sieve_main_bound {W : ℕ} (hW3 : 3 ≤ W) (hlogW : (2770 : ℝ) ≤ Real.log (W : ℝ)) :
    ∀ (N : ℕ) (ps : List ℕ), ps.length ≤ N → ps.Pairwise (· > ·) →
      (∀ p ∈ ps, p.Prime ∧ W < p) →
      ∀ (z D : ℝ), 0 < D → (W : ℝ) < z → (∀ p ∈ ps, (p : ℝ) ≤ z) →
        ((1 ≤ Real.log D / Real.log z →
          sieveSum true D ps invNat - prodV ps ≤ prodV ps * Phi (Real.log D / Real.log z)) ∧
         (3 ≤ Real.log D / Real.log z →
          prodV ps - sieveSum false D ps invNat ≤ prodV ps * Phi (Real.log D / Real.log z))) := by
  intro N
  have hW_pos : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hlogW_pos : 0 < Real.log (W : ℝ) := by linarith
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  induction N with
  | zero =>
    intro ps hlen _ _ z D _ _ _
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    constructor <;> intro _ <;>
      simp only [sieveSum, prodV_nil, invNat, Nat.cast_one, div_one, sub_self, one_mul] <;>
      exact by unfold Phi; positivity
  | succ N ih =>
    intro ps hlen hdesc hps z D hD_pos hz hpz
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogW_pos (Real.log_le_log hW_pos hz.le)
    have hVps_pos : 0 < prodV ps := prodV_pos ps fun p hp => (hps p hp).1.two_le
    have htail_props : ∀ (hi : List ℕ) (p : ℕ) (qs : List ℕ), ps = hi ++ p :: qs →
        qs.length ≤ N ∧ qs.Pairwise (· > ·) ∧ (∀ q ∈ qs, q.Prime ∧ W < q) ∧
        (W : ℝ) < (p : ℝ) ∧ (∀ q ∈ qs, (q : ℝ) ≤ (p : ℝ)) ∧ (p : ℝ) ≤ z := by
      intro hi p qs heq
      have hlen_qs : qs.length ≤ N := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_cons] at this
        omega
      have hdesc' : (p :: qs).Pairwise (· > ·) := (List.pairwise_append.mp (heq ▸ hdesc)).2.1
      obtain ⟨hp_gt, hqs_desc⟩ := List.pairwise_cons.mp hdesc'
      have hp_mem : p ∈ ps := heq ▸ List.mem_append_right hi (List.mem_cons_self ..)
      have hqs_mem : ∀ q ∈ qs, q ∈ ps := fun q hq =>
        heq ▸ List.mem_append_right hi (List.mem_cons_of_mem p hq)
      exact ⟨hlen_qs, hqs_desc, fun q hq => hps q (hqs_mem q hq),
        by exact_mod_cast (hps p hp_mem).2, fun q hq => by exact_mod_cast (hp_gt q hq).le, hpz p hp_mem⟩
    constructor
    · intro hs1
      set s := Real.log D / Real.log z
      have hlogD_pos : 0 < Real.log D := (div_pos_iff_of_pos_right hlogz_pos).mp (by linarith)
      let F : ℕ → ℝ := fun p => if (p : ℝ) ^ 4 ≤ D then Phi (Real.log D / Real.log (p : ℝ) - 1) else 1
      have hbuch : sieveSum true D ps invNat - prodV ps ≤ sumTail ps F := by
        apply buchstab_pos_le D ps F
        intro hi p qs heq
        obtain ⟨hlen_qs, hqs_desc, hqs_p, hwp, hqp, _⟩ := htail_props hi p qs heq
        have hp_pos : (0 : ℝ) < p := lt_trans hW_pos hwp
        have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlogW_pos (Real.log_le_log hW_pos hwp.le)
        dsimp only [F]
        split_ifs with hcut
        · have hlog_div : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
            rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
          have hs3 : 3 ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
            rw [hlog_div]
            have h4 : 4 * Real.log (p : ℝ) ≤ Real.log D := by
              rw [show (4 : ℝ) * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 4) by rw [Real.log_pow]; norm_num]
              exact Real.log_le_log (pow_pos hp_pos 4) hcut
            have : 4 ≤ Real.log D / Real.log (p : ℝ) := (le_div_iff₀ hlogp_pos).mpr h4
            linarith
          have hsub := (ih qs hlen_qs hqs_desc hqs_p (p : ℝ) (D / (p : ℝ)) (div_pos hD_pos hp_pos) hwp hqp).2 hs3
          rwa [hlog_div] at hsub
        · linarith
      refine hbuch.trans ?_
      by_cases hs4 : 4 ≤ s
      · have hF_eq : sumTail ps F = sumTail ps (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) := by
          apply sumTail_congr
          intro p hp
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hps p hp).1.pos
          have hlogp_le : Real.log (p : ℝ) ≤ Real.log z := Real.log_le_log hp_pos (hpz p hp)
          have h4 : 4 * Real.log (p : ℝ) ≤ Real.log D := by
            have : 4 * Real.log z ≤ Real.log D := (le_div_iff₀ hlogz_pos).mp hs4
            linarith
          have hpow4 : (p : ℝ) ^ 4 ≤ D := by
            rw [← Real.exp_log (pow_pos hp_pos 4), ← Real.exp_log hD_pos, Real.log_pow]
            exact Real.exp_le_exp.mpr (by push_cast; linarith)
          simp [F, hpow4]
        rw [hF_eq]
        have hst := sumTail_phi_le hW3 hlogW ps hdesc hps hz hD_pos hpz (by linarith)
        have hphi_shift : Phi (s - 1) = Real.exp 1 * Phi s := by
          unfold Phi
          rw [show -(s - 1) = 1 + -s by ring, Real.exp_add]
          ring
        have hcoeff : Real.exp 1 * (1 / 100 + (101 / 100 / s) * (51 / 50)) ≤ 1 := by
          have hdiv : 101 / 100 / s ≤ 101 / 100 / 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs4
          have hbr : 1 / 100 + (101 / 100 / s) * (51 / 50) ≤ 27 / 100 := by linarith
          have hnn : 0 ≤ 1 / 100 + (101 / 100 / s) * (51 / 50) := by positivity
          calc Real.exp 1 * (1 / 100 + (101 / 100 / s) * (51 / 50))
              ≤ 2.72 * (27 / 100) := mul_le_mul he_lt.le hbr hnn (by norm_num)
            _ ≤ 1 := by norm_num
        have hphi_nn : 0 ≤ Phi s := by unfold Phi; positivity
        rw [hphi_shift] at hst
        calc sumTail ps (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1))
            ≤ prodV ps * (Real.exp 1 * Phi s) * (1 / 100 + (101 / 100 / s) * (51 / 50)) := hst
          _ = prodV ps * Phi s * (Real.exp 1 * (1 / 100 + (101 / 100 / s) * (51 / 50))) := by ring
          _ ≤ prodV ps * Phi s * 1 := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hVps_pos.le hphi_nn)
          _ = prodV ps * Phi s := mul_one _
      · push Not at hs4
        set x4 := Real.exp (Real.log D / 4)
        have hsp := list_split_desc ps hdesc x4
        set hi := ps.filter (fun p : ℕ => decide (x4 < (p : ℝ)))
        set lo := ps.filter (fun p : ℕ => decide ((p : ℝ) ≤ x4))
        have hx4_pow : x4 ^ 4 = D := by
          dsimp only [x4]
          rw [← Real.exp_nat_mul]
          have : (4 : ℕ) * (Real.log D / 4) = Real.log D := by push_cast; ring
          rw [this, Real.exp_log hD_pos]
        have hhi_gt : ∀ p ∈ hi, D < (p : ℝ) ^ 4 := by
          intro p hp
          have hpx : x4 < (p : ℝ) := of_decide_eq_true (List.mem_filter.mp hp).2
          rw [← hx4_pow]
          exact pow_lt_pow_left₀ hpx (Real.exp_pos _).le (by norm_num)
        have hlo_le : ∀ p ∈ lo, (p : ℝ) ^ 4 ≤ D := by
          intro p hp
          have hpx : (p : ℝ) ≤ x4 := of_decide_eq_true (List.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hps p (List.mem_of_mem_filter hp)).1.pos
          rw [← hx4_pow]
          exact pow_le_pow_left₀ hp_pos.le hpx 4
        have hhi_F : ∀ p ∈ hi, F p ≤ 1 := by
          intro p hp
          simp [F, not_le_of_gt (hhi_gt p hp)]
        have hgt2 : ∀ p ∈ hi ++ lo, 2 ≤ p := by
          intro p hp
          rw [← hsp] at hp
          exact (hps p hp).1.two_le
        have hstep1 : sumTail ps F ≤ sumTail lo F + (prodV lo - prodV ps) := by
          have := sumTail_append_le hi lo F 1 hgt2 hhi_F
          rw [← hsp, mul_one] at this
          exact this
        have hlo_tail : sumTail lo F ≤ prodV lo * (27 / 100 : ℝ) := by
          cases hlo_eq : lo with
          | nil =>
            simp only [sumTail, prodV_nil]
            norm_num
          | cons q qs =>
            have hlo_desc : (q :: qs).Pairwise (· > ·) := hlo_eq ▸ hdesc.filter _
            have hlo_ps : ∀ p ∈ q :: qs, p.Prime ∧ W < p := fun p hp =>
              hps p (List.mem_of_mem_filter (hlo_eq ▸ hp))
            have hq_gt : (W : ℝ) < (q : ℝ) := by exact_mod_cast (hlo_ps q (List.mem_cons_self ..)).2
            have hq_pos : (0 : ℝ) < q := lt_trans hW_pos hq_gt
            have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlogW_pos (Real.log_le_log hW_pos hq_gt.le)
            have hlo_le_q : ∀ p ∈ q :: qs, (p : ℝ) ≤ (q : ℝ) := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact le_rfl
              · exact_mod_cast ((List.pairwise_cons.mp hlo_desc).1 p hp').le
            have hq_pow : (q : ℝ) ^ 4 ≤ D := hlo_le q (hlo_eq ▸ List.mem_cons_self ..)
            have hs'_ge4 : 4 ≤ Real.log D / Real.log (q : ℝ) := by
              rw [le_div_iff₀ hlogq_pos]
              have : 4 * Real.log (q : ℝ) = Real.log ((q : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
              rw [this]
              exact Real.log_le_log (pow_pos hq_pos 4) hq_pow
            have hF_lo : sumTail (q :: qs) F =
                sumTail (q :: qs) (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) := by
              apply sumTail_congr
              intro p hp
              simp [F, hlo_le p (hlo_eq ▸ hp)]
            rw [hF_lo]
            have hst := sumTail_phi_le hW3 hlogW (q :: qs) hlo_desc hlo_ps hq_gt hD_pos hlo_le_q (by linarith)
            have hVlo_pos : 0 < prodV (q :: qs) := prodV_pos (q :: qs) fun p hp => (hlo_ps p hp).1.two_le
            have hphi_le1 : Phi (Real.log D / Real.log (q : ℝ) - 1) ≤ 1 := by
              calc Phi (Real.log D / Real.log (q : ℝ) - 1) ≤ Phi 3 := by
                    unfold Phi
                    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
                _ ≤ 1 := phi_three_le_one
            have hc_le : 1 / 100 + (101 / 100 / (Real.log D / Real.log (q : ℝ))) * (51 / 50) ≤ 27 / 100 := by
              have hdiv : 101 / 100 / (Real.log D / Real.log (q : ℝ)) ≤ 101 / 100 / 4 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs'_ge4
              linarith
            have hphi_nn : 0 ≤ Phi (Real.log D / Real.log (q : ℝ) - 1) := by unfold Phi; positivity
            calc sumTail (q :: qs) (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1))
                ≤ prodV (q :: qs) * Phi (Real.log D / Real.log (q : ℝ) - 1) *
                    (1 / 100 + (101 / 100 / (Real.log D / Real.log (q : ℝ))) * (51 / 50)) := hst
              _ ≤ prodV (q :: qs) * 1 * (27 / 100) := by
                  apply mul_le_mul
                  · exact mul_le_mul_of_nonneg_left hphi_le1 hVlo_pos.le
                  · exact hc_le
                  · positivity
                  · linarith
              _ = prodV (q :: qs) * (27 / 100) := by ring
        have hratio := prodV_ratio_thresh hW3 hlogW ps hdesc hps hz hD_pos hpz (by linarith) hs4.le
        have hcomb : sumTail ps F ≤ prodV ps * ((257 / 50 : ℝ) / s - 1) := by
          have h1 : sumTail ps F ≤ (127 / 100 : ℝ) * prodV lo - prodV ps := by linarith
          have h2 : (127 / 100 : ℝ) * prodV lo ≤
              (127 / 100 : ℝ) * ((101 / 100 : ℝ) * (4 / s) * prodV ps) :=
            mul_le_mul_of_nonneg_left hratio (by norm_num)
          have h3 : (127 / 100 : ℝ) * (101 / 100 : ℝ) * 4 ≤ 257 / 50 := by norm_num
          have hs_pos : 0 < s := by linarith
          have h4 : (127 / 100 : ℝ) * ((101 / 100 : ℝ) * (4 / s) * prodV ps) ≤
              prodV ps * ((257 / 50 : ℝ) / s) := by
            have hrew : (127 / 100 : ℝ) * ((101 / 100 : ℝ) * (4 / s) * prodV ps) =
                ((127 / 100 : ℝ) * (101 / 100 : ℝ) * 4) * (prodV ps / s) := by ring
            have hrew2 : prodV ps * ((257 / 50 : ℝ) / s) = (257 / 50 : ℝ) * (prodV ps / s) := by ring
            rw [hrew, hrew2]
            exact mul_le_mul_of_nonneg_right h3 (div_nonneg hVps_pos.le hs_pos.le)
          linarith
        exact hcomb.trans (mul_le_mul_of_nonneg_left (phi_linear_bound hs1 hs4.le) hVps_pos.le)
    · intro hs3
      set s := Real.log D / Real.log z
      have hlogD_pos : 0 < Real.log D := (div_pos_iff_of_pos_right hlogz_pos).mp (by linarith)
      have hcut : ∀ p ∈ ps, (p : ℝ) ^ 3 ≤ D := by
        intro p hp
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hps p hp).1.pos
        have hlogp_le : Real.log (p : ℝ) ≤ Real.log z := Real.log_le_log hp_pos (hpz p hp)
        have h3 : 3 * Real.log (p : ℝ) ≤ Real.log D := by
          have : 3 * Real.log z ≤ Real.log D := (le_div_iff₀ hlogz_pos).mp hs3
          linarith
        rw [← Real.exp_log (pow_pos hp_pos 3), ← Real.exp_log hD_pos, Real.log_pow]
        exact Real.exp_le_exp.mpr (by push_cast; linarith)
      have hbuch : prodV ps - sieveSum false D ps invNat ≤
          sumTail ps (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) := by
        apply buchstab_neg_le D ps _ hcut
        intro hi p qs heq
        obtain ⟨hlen_qs, hqs_desc, hqs_p, hwp, hqp, hpz_p⟩ := htail_props hi p qs heq
        have hp_pos : (0 : ℝ) < p := lt_trans hW_pos hwp
        have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlogW_pos (Real.log_le_log hW_pos hwp.le)
        have hlog_div : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
          rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
        have hs1' : 1 ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
          rw [hlog_div]
          have h1 : s ≤ Real.log D / Real.log (p : ℝ) :=
            div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos (Real.log_le_log hp_pos hpz_p)
          linarith
        have hsub := (ih qs hlen_qs hqs_desc hqs_p (p : ℝ) (D / (p : ℝ)) (div_pos hD_pos hp_pos) hwp hqp).1 hs1'
        rwa [hlog_div] at hsub
      have hst := sumTail_phi_le hW3 hlogW ps hdesc hps hz hD_pos hpz hs3
      have hphi_shift : Phi (s - 1) = Real.exp 1 * Phi s := by
        unfold Phi
        rw [show -(s - 1) = 1 + -s by ring, Real.exp_add]
        ring
      have hcoeff : Real.exp 1 * (1 / 100 + (101 / 100 / s) * (51 / 50)) ≤ 1 := by
        have hdiv : 101 / 100 / s ≤ 101 / 100 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs3
        have hbr : 1 / 100 + (101 / 100 / s) * (51 / 50) ≤ 1 / 100 + (101 / 100 / 3) * (51 / 50) := by
          linarith
        have hnn : 0 ≤ 1 / 100 + (101 / 100 / s) * (51 / 50) := by positivity
        calc Real.exp 1 * (1 / 100 + (101 / 100 / s) * (51 / 50))
            ≤ 2.72 * (1 / 100 + (101 / 100 / 3) * (51 / 50)) :=
              mul_le_mul he_lt.le hbr hnn (by norm_num)
          _ ≤ 1 := by norm_num
      have hphi_nn : 0 ≤ Phi s := by unfold Phi; positivity
      rw [hphi_shift] at hst
      calc prodV ps - sieveSum false D ps invNat
          ≤ sumTail ps (fun p => Phi (Real.log D / Real.log (p : ℝ) - 1)) := hbuch
        _ ≤ prodV ps * (Real.exp 1 * Phi s) * (1 / 100 + (101 / 100 / s) * (51 / 50)) := hst
        _ = prodV ps * Phi s * (Real.exp 1 * (1 / 100 + (101 / 100 / s) * (51 / 50))) := by ring
        _ ≤ prodV ps * Phi s * 1 := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hVps_pos.le hphi_nn)
        _ = prodV ps * Phi s := mul_one _

/- Section 4: Interval CRT Counting and Rough-Integer Lower Bound -/

private lemma card_Ico_modEq_exact (M Q r : ℕ) (hQ : 0 < Q) (hr : r < Q) :
    ((Finset.Ico 0 M).filter (fun n => n % Q = r)).card = (M + (Q - 1 - r)) / Q := by
  induction M with
  | zero =>
    simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | succ m ih =>
    have hsp : Finset.Ico 0 (m + 1) = insert m (Finset.Ico 0 m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.filter_insert]
    have hnot : m ∉ (Finset.Ico 0 m).filter (fun n => n % Q = r) := by simp
    have hQ1r : Q - 1 - r < Q := by omega
    have hsum_mod : (m + (Q - 1 - r)) % Q = (m % Q + (Q - 1 - r)) % Q := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hQ1r]
    have hreord : m + 1 + (Q - 1 - r) = m + (Q - 1 - r) + 1 := by omega
    split_ifs with hmod
    · rw [Finset.card_insert_of_notMem hnot, ih, hreord]
      have hqmod : (m + (Q - 1 - r)) % Q = Q - 1 := by
        rw [hsum_mod, hmod, show r + (Q - 1 - r) = Q - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have hda := Nat.div_add_mod (m + (Q - 1 - r)) Q
      rw [hqmod] at hda
      have heq : m + (Q - 1 - r) + 1 = Q * ((m + (Q - 1 - r)) / Q + 1) := by
        rw [mul_add, mul_one]; omega
      rw [heq, Nat.mul_div_cancel_left _ hQ]
    · rw [ih, hreord]
      have hqmod : (m + (Q - 1 - r)) % Q ≠ Q - 1 := by
        intro heq
        rw [hsum_mod] at heq
        have hlt := Nat.mod_lt m hQ
        by_cases hle : m % Q + (Q - 1 - r) < Q
        · rw [Nat.mod_eq_of_lt hle] at heq
          exact hmod (by omega)
        · have hsub : (m % Q + (Q - 1 - r)) % Q = m % Q + (Q - 1 - r) - Q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at heq
          omega
      have hda := Nat.div_add_mod (m + (Q - 1 - r)) Q
      have hlt := Nat.mod_lt (m + (Q - 1 - r)) hQ
      have hlt1 : (m + (Q - 1 - r)) % Q + 1 < Q := by clear hsum_mod hreord; omega
      have heq : m + (Q - 1 - r) + 1 =
          Q * ((m + (Q - 1 - r)) / Q) + ((m + (Q - 1 - r)) % Q + 1) := by omega
      rw [heq, Nat.mul_add_div hQ, Nat.div_eq_of_lt hlt1, add_zero]

private lemma card_Ioc_modEq_approx (M B Q r : ℕ) (hQ : 0 < Q) :
    |(((Finset.Ioc M (M + B)).filter (fun k => k ≡ r [MOD Q])).card : ℝ) - (B : ℝ) / (Q : ℝ)| ≤ 1 := by
  have hbij : ((Finset.Ioc M (M + B)).filter (fun k => k ≡ r [MOD Q])).card =
      ((Finset.Ico 0 B).filter (fun j => j % Q = ((r % Q + Q - (M + 1) % Q) % Q))).card := by
    refine Finset.card_bij (fun k _ => k - (M + 1)) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hkI, hkM⟩ := Finset.mem_filter.mp hk
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hkI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
      change k % Q = r % Q at hkM
      have hk_eq : k = (M + 1) + (k - (M + 1)) := by omega
      have hlt1 := Nat.mod_lt (M + 1) hQ
      have hlt2 := Nat.mod_lt r hQ
      have hlt3 := Nat.mod_lt (k - (M + 1)) hQ
      have hadd : ((M + 1) % Q + (k - (M + 1)) % Q) % Q = r % Q := by
        rw [← Nat.add_mod, ← hk_eq, hkM]
      by_cases hle : (M + 1) % Q + (k - (M + 1)) % Q < Q
      · rw [Nat.mod_eq_of_lt hle] at hadd
        have hval : r % Q + Q - (M + 1) % Q = (k - (M + 1)) % Q + Q := by omega
        rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt hlt3]
      · have hsub : ((M + 1) % Q + (k - (M + 1)) % Q) % Q = (M + 1) % Q + (k - (M + 1)) % Q - Q := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hadd
        have hval : r % Q + Q - (M + 1) % Q = (k - (M + 1)) % Q := by omega
        rw [hval, Nat.mod_eq_of_lt hlt3]
    · intro k1 hk1 k2 hk2 heq
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk1).1).1
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk2).1).1
      omega
    · intro j hj
      obtain ⟨hjI, hjM⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, hjB⟩ := Finset.mem_Ico.mp hjI
      refine ⟨M + 1 + j, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      change (M + 1 + j) % Q = r % Q
      rw [Nat.add_mod, hjM]
      have hlt1 := Nat.mod_lt (M + 1) hQ
      have hlt2 := Nat.mod_lt r hQ
      have hmod1 : ((M + 1) % Q + (r % Q + Q - (M + 1) % Q) % Q) % Q =
          ((M + 1) % Q + (r % Q + Q - (M + 1) % Q)) % Q := by
        simp [Nat.add_mod]
      rw [hmod1]
      have heq : (M + 1) % Q + (r % Q + Q - (M + 1) % Q) = r % Q + Q := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
  rw [hbij]
  set r' := (r % Q + Q - (M + 1) % Q) % Q
  have hr' : r' < Q := Nat.mod_lt _ hQ
  rw [card_Ico_modEq_exact B Q r' hQ hr']
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hle1 : B / Q ≤ (B + (Q - 1 - r')) / Q := Nat.div_le_div_right (by omega)
  have hle2 : (B + (Q - 1 - r')) / Q ≤ B / Q + 1 := by
    have h1 : B + (Q - 1 - r') ≤ B + Q := by omega
    calc (B + (Q - 1 - r')) / Q ≤ (B + Q) / Q := Nat.div_le_div_right h1
      _ = B / Q + 1 := Nat.add_div_right B hQ
  have hlo : (B : ℝ) / (Q : ℝ) - 1 < ((B / Q : ℕ) : ℝ) := by
    have hlt : B < Q * (B / Q + 1) := by
      have := Nat.div_add_mod B Q
      have := Nat.mod_lt B hQ
      nlinarith
    have hlt' : (B : ℝ) < (Q : ℝ) * (((B / Q : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have := (div_lt_iff₀' hQ_pos).mpr hlt'
    linarith
  have hhi : ((B / Q : ℕ) : ℝ) ≤ (B : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos]
    exact_mod_cast Nat.div_mul_le_self B Q
  have hcast1 : ((B / Q : ℕ) : ℝ) ≤ (((B + (Q - 1 - r')) / Q : ℕ) : ℝ) := by exact_mod_cast hle1
  have hcast2 : (((B + (Q - 1 - r')) / Q : ℕ) : ℝ) ≤ ((B / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hle2
  rw [abs_le]
  constructor <;> linarith

private lemma card_Ioc_modEq_dvd_approx (W M B d : ℕ) (hd0 : 0 < d)
    (hcop : Nat.Coprime d (smallPrimorial W)) :
    |(((Finset.Ioc M (M + B)).filter (fun k => k ≡ 1 [MOD smallPrimorial W] ∧ d ∣ k)).card : ℝ) -
      ((B : ℝ) / (smallPrimorial W : ℝ)) * invNat d| ≤ 1 := by
  let cr := Nat.chineseRemainder hcop 0 1
  have hiff : ∀ k : ℕ, (k ≡ 1 [MOD smallPrimorial W] ∧ d ∣ k) ↔ k ≡ cr.val [MOD (d * smallPrimorial W)] := by
    intro k
    constructor
    · rintro ⟨h1, hdvd⟩
      have h0 : k ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdvd
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨h0.trans cr.property.1.symm, h1.trans cr.property.2.symm⟩
    · intro h
      have ⟨h0, h1⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr h
      exact ⟨h1.trans cr.property.2, Nat.modEq_zero_iff_dvd.mp (h0.trans cr.property.1)⟩
  have hcard : ((Finset.Ioc M (M + B)).filter (fun k => k ≡ 1 [MOD smallPrimorial W] ∧ d ∣ k)).card =
      ((Finset.Ioc M (M + B)).filter (fun k => k ≡ cr.val [MOD (d * smallPrimorial W)])).card := by
    congr 1
    ext k
    simp only [Finset.mem_filter, hiff]
  rw [hcard]
  have hrew : ((B : ℝ) / (smallPrimorial W : ℝ)) * invNat d = (B : ℝ) / ((d * smallPrimorial W : ℕ) : ℝ) := by
    unfold invNat
    push_cast
    ring
  rw [hrew]
  exact card_Ioc_modEq_approx M B (d * smallPrimorial W) cr.val (Nat.mul_pos hd0 (smallPrimorial_pos W))

private lemma rough_Ioc_lower_bound {W : ℕ} (hW3 : 3 ≤ W) (hlogW : (2770 : ℝ) ≤ Real.log (W : ℝ))
    (M B y : ℕ) (hy : W < y) :
    let D := (y : ℝ) ^ (15 / 4 : ℝ)
    ((B : ℝ) / (smallPrimorial W : ℝ)) * ((100 / 101 : ℝ) * (Real.log (W : ℝ) / Real.log (y : ℝ))) * (1 / 2) - D ≤
      (((Finset.Ioc M (M + B)).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ k → y < p)).card : ℝ) := by
  intro D
  let Pset : Finset ℕ := (Finset.Ioc W y).filter Nat.Prime
  let ps : List ℕ := Pset.sort (· ≥ ·)
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ Pset := fun p => Finset.mem_sort (· ≥ ·)
  have hps_nd : ps.Nodup := Pset.sort_nodup (· ≥ ·)
  have hps_ge : ps.Pairwise (· ≥ ·) := Finset.pairwise_sort Pset (· ≥ ·)
  have hps_desc : ps.Pairwise (· > ·) := by
    have h1 := List.pairwise_and_iff.mpr ⟨hps_ge, List.nodup_iff_pairwise_ne.mp hps_nd⟩
    exact h1.imp fun ⟨hge, hne⟩ => lt_of_le_of_ne hge hne.symm
  have hps_props : ∀ p ∈ ps, p.Prime ∧ W < p := by
    intro p hp
    have hm := Finset.mem_filter.mp ((hps_mem p).mp hp)
    exact ⟨hm.2, (Finset.mem_Ioc.mp hm.1).1⟩
  have hps_prime : ∀ p ∈ ps, p.Prime := fun p hp => (hps_props p hp).1
  have hps_le_y : ∀ p ∈ ps, (p : ℝ) ≤ (y : ℝ) := by
    intro p hp
    exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((hps_mem p).mp hp)).1).2
  have hW_pos : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hy_gt : (W : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hy_pos : (0 : ℝ) < y := lt_trans hW_pos hy_gt
  have hD_pos : 0 < D := Real.rpow_pos_of_pos hy_pos _
  have hD_ge1 : 1 ≤ D := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ y)) (by norm_num)
  have hlogD : Real.log D = (15 / 4 : ℝ) * Real.log (y : ℝ) := Real.log_rpow hy_pos _
  have hlogy_pos : 0 < Real.log (y : ℝ) :=
    lt_of_lt_of_le (by linarith) (Real.log_le_log hW_pos hy_gt.le)
  have hs_eq : Real.log D / Real.log (y : ℝ) = 15 / 4 := by
    rw [hlogD, mul_div_cancel_right₀ _ hlogy_pos.ne']
  let A' : Finset ℕ := (Finset.Ioc M (M + B)).filter (fun k => k ≡ 1 [MOD smallPrimorial W])
  let countD : ℕ → ℝ := fun d => ((A'.filter (fun k => d ∣ k)).card : ℝ)
  let errD : ℕ → ℝ := fun d => countD d - ((B : ℝ) / (smallPrimorial W : ℝ)) * invNat d
  have hsieve_le_card : sieveSum false D ps countD ≤
      (((Finset.Ioc M (M + B)).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ k → y < p)).card : ℝ) := by
    have hcount_eq : ∀ d, (∀ q ∈ d.primeFactors, q ∈ ps) → d ≠ 0 → Squarefree d →
        countD d = ∑ k ∈ A', if ∀ q ∈ d.primeFactors, q ∣ k then (1 : ℝ) else 0 := by
      intro d _ hd0 hsq
      unfold countD
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : d ∣ k ↔ ∀ q ∈ d.primeFactors, q ∣ k := by
        constructor
        · intro hdk q hq
          exact dvd_trans (Nat.dvd_of_mem_primeFactors hq) hdk
        · intro hq
          have hprod_eq : ∏ q ∈ d.primeFactors, q = d := Nat.prod_primeFactors_of_squarefree hsq
          rw [← hprod_eq]
          exact Finset.prod_primes_dvd _ (fun q hq' => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hq')) hq
      split_ifs <;> simp_all
    rw [sieveSum_congr_primes false D ps countD _ hcount_eq hps_prime hps_nd,
      sieveSum_finset_sum]
    have hpt : ∑ k ∈ A', sieveSum false D ps (fun d => if ∀ q ∈ d.primeFactors, q ∣ k then 1 else 0) ≤
        ∑ k ∈ A', if ∀ p ∈ ps, ¬ p ∣ k then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact (sieveSum_indicator ps (fun p => p ∣ k) hps_prime hps_nd).2 D
    refine hpt.trans ?_
    rw [Finset.sum_boole]
    have hsub : A'.filter (fun k => ∀ p ∈ ps, ¬ p ∣ k) ⊆
        (Finset.Ioc M (M + B)).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ k → y < p) := by
      intro k hk
      obtain ⟨hkA, hkps⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkI, hkMod⟩ := Finset.mem_filter.mp hkA
      refine Finset.mem_filter.mpr ⟨hkI, fun p hp hpk => ?_⟩
      by_contra hle
      push Not at hle
      by_cases hpW : p ≤ W
      · have hpP : p ∣ smallPrimorial W := dvd_smallPrimorial_of_prime_le hp hpW
        have h1 : k ≡ 1 [MOD p] := hkMod.of_dvd hpP
        have h0 : k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
        have h01 : 0 ≡ 1 [MOD p] := h0.symm.trans h1
        have hmod : 0 % p = 1 % p := h01
        rw [Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at hmod
        omega
      · push Not at hpW
        have hmem : p ∈ ps := (hps_mem p).mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpW, hle⟩, hp⟩)
        exact hkps p hmem hpk
    exact_mod_cast Finset.card_le_card hsub
  have hdecomp : sieveSum false D ps countD =
      ((B : ℝ) / (smallPrimorial W : ℝ)) * sieveSum false D ps invNat + sieveSum false D ps errD := by
    have hfun : countD = fun d => ((B : ℝ) / (smallPrimorial W : ℝ)) * invNat d + errD d := by
      ext d; dsimp only [errD]; ring
    conv_lhs => rw [hfun]
    rw [sieveSum_add, sieveSum_smul]
  have hmain_raw := (sieve_main_bound hW3 hlogW ps.length ps le_rfl hps_desc hps_props (y : ℝ) D hD_pos hy_gt hps_le_y).2
    (by rw [hs_eq]; norm_num)
  rw [hs_eq] at hmain_raw
  have hV_pos : 0 < prodV ps := prodV_pos ps fun p hp => (hps_prime p hp).two_le
  have hmain_sieve : prodV ps * (1 / 2 : ℝ) ≤ sieveSum false D ps invNat := by
    have hphi := phi_fifteen_fourths_le_half
    nlinarith
  have hV_lower : (100 / 101 : ℝ) * (Real.log (W : ℝ) / Real.log (y : ℝ)) ≤ prodV ps := by
    have hinv : (prodV ps)⁻¹ ≤ (101 / 100 : ℝ) * (Real.log (y : ℝ) / Real.log (W : ℝ)) := by
      rw [prodV_eq_finset_prod ps hps_nd, ← Finset.prod_inv_distrib]
      apply prod_inv_one_sub_le_real hW3 hlogW le_rfl hy_gt.le ps.toFinset
      intro p hp
      have hm := List.mem_toFinset.mp hp
      exact ⟨(hps_props p hm).1, by exact_mod_cast (hps_props p hm).2, hps_le_y p hm⟩
    have hlogW_pos : 0 < Real.log (W : ℝ) := by linarith
    have h1 := inv_anti₀ (inv_pos.mpr hV_pos) hinv
    rw [inv_inv] at h1
    have hrew : ((101 / 100 : ℝ) * (Real.log (y : ℝ) / Real.log (W : ℝ)))⁻¹ =
        (100 / 101 : ℝ) * (Real.log (W : ℝ) / Real.log (y : ℝ)) := by
      field_simp [hlogW_pos.ne', hlogy_pos.ne']
    rwa [hrew] at h1
  have herr_le : |sieveSum false D ps errD| ≤ D := by
    refine (abs_sieveSum_le false D ps errD).trans ?_
    refine (sieveAbs_le_of_le false D ps (fun d => |errD d|) (fun _ => 1) ?_ hps_prime hps_nd).trans
      (sieveAbs_one_le false D ps hps_prime hps_nd hD_ge1)
    intro d hd hd0 _
    have hcop : Nat.Coprime d (smallPrimorial W) :=
      coprime_smallPrimorial_of_pos_gt hd0 fun p hp => (hps_props p (hd p hp)).2
    have hfil : A'.filter (fun k => d ∣ k) =
        (Finset.Ioc M (M + B)).filter (fun k => k ≡ 1 [MOD smallPrimorial W] ∧ d ∣ k) := by
      ext k; simp [A', and_assoc]
    dsimp only [errD, countD]
    rw [hfil]
    exact card_Ioc_modEq_dvd_approx W M B d (Nat.pos_of_ne_zero hd0) hcop
  have herr_ge : -D ≤ sieveSum false D ps errD := (abs_le.mp herr_le).1
  have hBP_nn : 0 ≤ (B : ℝ) / (smallPrimorial W : ℝ) :=
    div_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg _)
  have hprod_ge : ((B : ℝ) / (smallPrimorial W : ℝ)) * ((100 / 101 : ℝ) * (Real.log (W : ℝ) / Real.log (y : ℝ))) * (1 / 2) ≤
      ((B : ℝ) / (smallPrimorial W : ℝ)) * sieveSum false D ps invNat := by
    calc ((B : ℝ) / (smallPrimorial W : ℝ)) * ((100 / 101 : ℝ) * (Real.log (W : ℝ) / Real.log (y : ℝ))) * (1 / 2)
        = ((B : ℝ) / (smallPrimorial W : ℝ)) * (((100 / 101 : ℝ) * (Real.log (W : ℝ) / Real.log (y : ℝ))) * (1 / 2)) := by ring
      _ ≤ ((B : ℝ) / (smallPrimorial W : ℝ)) * (prodV ps * (1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV_lower (by norm_num)) hBP_nn
      _ ≤ ((B : ℝ) / (smallPrimorial W : ℝ)) * sieveSum false D ps invNat :=
          mul_le_mul_of_nonneg_left hmain_sieve hBP_nn
  linarith

/- Section 5: Asymptotic Closing for H1 -/

private lemma exists_good_W : ∃ W : ℕ, 3 ≤ W ∧ (2770 : ℝ) ≤ Real.log (W : ℝ) := by
  obtain ⟨W, hW⟩ := exists_nat_gt (Real.exp 2770)
  refine ⟨max W 3, le_max_right _ _, ?_⟩
  have h1 : Real.exp 2770 < ((max W 3 : ℕ) : ℝ) :=
    lt_of_lt_of_le hW (by exact_mod_cast le_max_left W 3)
  have h2 := Real.log_lt_log (Real.exp_pos 2770) h1
  rw [Real.log_exp] at h2
  exact h2.le

private lemma rough_multiples_ge_rough_Ioc (X m a B y : ℕ)
    (haX : a ≤ X) (hya : y < a) (ha : a.Prime) :
    ((Finset.Ioc (m / a) (m / a + B)).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ k → y < p)).card ≤
      ((Finset.Ioc m (m + B * X)).filter
        (fun v => a ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p)).card := by
  refine Finset.card_le_card_of_injOn (fun k => a * k) ?_ ?_
  · intro k hk
    obtain ⟨hkI, hkR⟩ := Finset.mem_filter.mp hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hkI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right a k, ?_⟩
    · have hdm := Nat.div_add_mod m a
      have hml := Nat.mod_lt m ha.pos
      have : m / a + 1 ≤ k := h1
      have : a * (m / a + 1) ≤ a * k := Nat.mul_le_mul_left a this
      nlinarith
    · calc a * k ≤ a * (m / a + B) := Nat.mul_le_mul_left a h2
        _ = a * (m / a) + B * a := by ring
        _ ≤ m + B * X := Nat.add_le_add (Nat.mul_div_le m a) (Nat.mul_le_mul_left B haX)
    · intro p hp hpak
      rcases hp.dvd_mul.mp hpak with hpa | hpk
      · have heq := (Nat.prime_dvd_prime_iff_eq hp ha).mp hpa
        omega
      · exact hkR p hp hpk
  · intro k1 _ k2 _ heq
    exact Nat.eq_of_mul_eq_mul_left ha.pos heq

end OMA.P_Erdos711_erdos_711_parts_i_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1.H1 := by
  classical
  open OMA.P_Erdos711_erdos_711_parts_i_R1_H1_R1_H1 in
  intro η hη
  obtain ⟨W, hW3, hlogW⟩ := exists_good_W
  have hW_pos : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hPW_pos : (0 : ℝ) < smallPrimorial W := by exact_mod_cast smallPrimorial_pos W
  have hlogW_pos : 0 < Real.log (W : ℝ) := by linarith
  have hlog_pow : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (η / 16))
      Filter.atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (by positivity : 0 < η / 16)
    exact (h1.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hpow_top : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (η / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < η / 4)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_inv_log : Filter.Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have h_c_top : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ η / (1 + Real.log (n : ℝ)) ^ 2)
      Filter.atTop Filter.atTop := by
    have hlo : Filter.Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) / (n : ℝ) ^ (η / 2))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (η / 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp tendsto_natCast_atTop_atTop)
      have h2 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (η / 2)) Filter.atTop (nhds 0) :=
        ((isLittleO_log_rpow_atTop (by positivity : 0 < η / 2)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      simpa [add_div] using h1.add h2
    have hsq : Filter.Tendsto (fun n : ℕ => ((1 + Real.log (n : ℝ)) / (n : ℝ) ^ (η / 2)) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using hlo.pow 2
    rw [Filter.tendsto_atTop]
    intro M
    have hmax_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hpos_ev : ∀ᶠ n : ℕ in Filter.atTop,
        0 < ((1 + Real.log (n : ℝ)) / (n : ℝ) ^ (η / 2)) ^ 2 ∧
        ((1 + Real.log (n : ℝ)) / (n : ℝ) ^ (η / 2)) ^ 2 < (max M 1)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
        hsq.eventually (gt_mem_nhds (inv_pos.mpr hmax_pos))] with n hn hlt
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      exact ⟨by positivity, hlt⟩
    filter_upwards [hpos_ev, Filter.eventually_ge_atTop (2 : ℕ)] with n ⟨hpos, hlt⟩ hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hrew : (n : ℝ) ^ η / (1 + Real.log (n : ℝ)) ^ 2 =
        (((1 + Real.log (n : ℝ)) / (n : ℝ) ^ (η / 2)) ^ 2)⁻¹ := by
      rw [div_pow, inv_div, ← Real.rpow_natCast ((n : ℝ) ^ (η / 2)) 2, ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring
    rw [hrew]
    have hinv : max M 1 < (((1 + Real.log (n : ℝ)) / (n : ℝ) ^ (η / 2)) ^ 2)⁻¹ :=
      (lt_inv_comm₀ hpos hmax_pos).mp hlt
    exact (le_max_left M 1).trans hinv.le
  let K : ℝ := (200 : ℝ) / (101 * (smallPrimorial W : ℝ) * η) * Real.log (W : ℝ)
  have hK_pos : 0 < K := by positivity
  filter_upwards [
    Filter.eventually_ge_atTop (2 : ℕ),
    hpow_top.eventually (Filter.eventually_ge_atTop ((W : ℝ) + 2)),
    h_c_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    hlog_pow.eventually (gt_mem_nhds (by positivity : 0 < K / 2)),
    h_inv_log.eventually (gt_mem_nhds (by positivity : 0 < K / 2))
  ] with n hn hy_big hc_big hrem_small hinv_small
  dsimp only
  set y := ⌊(n : ℝ) ^ (η / 4)⌋₊
  set B := ⌈(n : ℝ) ^ η⌉₊
  set c := ⌊(n : ℝ) ^ η / (1 + Real.log (n : ℝ)) ^ 2⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hyW : W < y := by
    have h1 : (W : ℝ) + 1 < (n : ℝ) ^ (η / 4) := by linarith
    have h2 : W + 1 ≤ y := Nat.le_floor (by exact_mod_cast h1.le)
    omega
  have hy_pos : 0 < y := by omega
  have hc_pos : 0 < c := by
    have : 1 ≤ c := Nat.le_floor (by exact_mod_cast hc_big)
    omega
  refine ⟨hy_pos, hc_pos, ?_⟩
  intro X hX m a haX hya ha
  have h1 := rough_multiples_ge_rough_Ioc X m a B y haX hya ha
  have h2 := rough_Ioc_lower_bound hW3 hlogW (m / a) B y hyW
  have hB_ge : (n : ℝ) ^ η ≤ (B : ℝ) := Nat.le_ceil _
  have hy_le : (y : ℝ) ≤ (n : ℝ) ^ (η / 4) := Nat.floor_le (by positivity)
  have hy_posR : (0 : ℝ) < y := by exact_mod_cast hy_pos
  have hlogy_pos : 0 < Real.log (y : ℝ) :=
    lt_of_lt_of_le hlogW_pos (Real.log_le_log hW_pos (by exact_mod_cast hyW.le))
  have hlogy_le : Real.log (y : ℝ) ≤ (η / 4) * Real.log (n : ℝ) := by
    calc Real.log (y : ℝ) ≤ Real.log ((n : ℝ) ^ (η / 4)) := Real.log_le_log hy_posR hy_le
      _ = (η / 4) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have hmain_ge : K * ((n : ℝ) ^ η / Real.log (n : ℝ)) ≤
      ((B : ℝ) / (smallPrimorial W : ℝ)) * ((100 / 101 : ℝ) * (Real.log (W : ℝ) / Real.log (y : ℝ))) * (1 / 2) := by
    have hinv_logy : 1 / ((η / 4) * Real.log (n : ℝ)) ≤ 1 / Real.log (y : ℝ) :=
      one_div_le_one_div_of_le hlogy_pos hlogy_le
    have hstep1 : ((n : ℝ) ^ η / (smallPrimorial W : ℝ)) * ((100 / 101 : ℝ) * (Real.log (W : ℝ) / ((η / 4) * Real.log (n : ℝ)))) * (1 / 2) ≤
        ((B : ℝ) / (smallPrimorial W : ℝ)) * ((100 / 101 : ℝ) * (Real.log (W : ℝ) / Real.log (y : ℝ))) * (1 / 2) := by
      have ha1 : (n : ℝ) ^ η / (smallPrimorial W : ℝ) ≤ (B : ℝ) / (smallPrimorial W : ℝ) :=
        div_le_div_of_nonneg_right hB_ge hPW_pos.le
      have ha2 : Real.log (W : ℝ) / ((η / 4) * Real.log (n : ℝ)) ≤ Real.log (W : ℝ) / Real.log (y : ℝ) := by
        rw [div_eq_mul_one_div (Real.log (W : ℝ)), div_eq_mul_one_div (Real.log (W : ℝ))]
        exact mul_le_mul_of_nonneg_left hinv_logy hlogW_pos.le
      have hb2 : (100 / 101 : ℝ) * (Real.log (W : ℝ) / ((η / 4) * Real.log (n : ℝ))) ≤
          (100 / 101 : ℝ) * (Real.log (W : ℝ) / Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left ha2 (by norm_num)
      have hmul := mul_le_mul ha1 hb2 (by positivity) (by positivity)
      linarith
    have hrew : K * ((n : ℝ) ^ η / Real.log (n : ℝ)) =
        ((n : ℝ) ^ η / (smallPrimorial W : ℝ)) * ((100 / 101 : ℝ) * (Real.log (W : ℝ) / ((η / 4) * Real.log (n : ℝ)))) * (1 / 2) := by
      dsimp only [K]
      field_simp [hPW_pos.ne', hη.ne', hlogn_pos.ne']
      ring
    linarith
  have hD_le : (y : ℝ) ^ (15 / 4 : ℝ) ≤ (K / 2) * ((n : ℝ) ^ η / Real.log (n : ℝ)) := by
    have hpow1 : (y : ℝ) ^ (15 / 4 : ℝ) ≤ (n : ℝ) ^ (15 * η / 16) := by
      calc (y : ℝ) ^ (15 / 4 : ℝ) ≤ ((n : ℝ) ^ (η / 4)) ^ (15 / 4 : ℝ) :=
            Real.rpow_le_rpow hy_posR.le hy_le (by norm_num)
        _ = (n : ℝ) ^ ((η / 4) * (15 / 4)) := (Real.rpow_mul hn_pos.le _ _).symm
        _ = (n : ℝ) ^ (15 * η / 16) := by congr 1; ring
    have hpow_split : (n : ℝ) ^ η = (n : ℝ) ^ (15 * η / 16) * (n : ℝ) ^ (η / 16) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have h2' : Real.log (n : ℝ) < (K / 2) * (n : ℝ) ^ (η / 16) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hrem_small
    have h3' : (n : ℝ) ^ (15 * η / 16) * Real.log (n : ℝ) ≤ (K / 2) * (n : ℝ) ^ η := by
      rw [hpow_split]
      have := mul_le_mul_of_nonneg_left h2'.le (Real.rpow_pos_of_pos hn_pos (15 * η / 16)).le
      linarith
    have h4' : (n : ℝ) ^ (15 * η / 16) ≤ (K / 2) * ((n : ℝ) ^ η / Real.log (n : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hlogn_pos]
      linarith
    exact hpow1.trans h4'
  have hc_le : (c : ℝ) ≤ (K / 2) * ((n : ℝ) ^ η / Real.log (n : ℝ)) := by
    have hc1 : (c : ℝ) ≤ (n : ℝ) ^ η / (1 + Real.log (n : ℝ)) ^ 2 := Nat.floor_le (by positivity)
    have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ (1 + Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogn_pos.le (by linarith) 2
    have hc2 : (n : ℝ) ^ η / (1 + Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ η / Real.log (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_sq
    have hc3 : (n : ℝ) ^ η / Real.log (n : ℝ) ^ 2 = (1 / Real.log (n : ℝ)) * ((n : ℝ) ^ η / Real.log (n : ℝ)) := by
      field_simp [hlogn_pos.ne']
    have hc4 : (1 / Real.log (n : ℝ)) * ((n : ℝ) ^ η / Real.log (n : ℝ)) ≤
        (K / 2) * ((n : ℝ) ^ η / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hinv_small.le (by positivity)
    linarith
  have hfinal_real : (c : ℝ) ≤
      (((Finset.Ioc m (m + B * X)).filter
        (fun v => a ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p)).card : ℝ) := by
    have h1' : (((Finset.Ioc (m / a) (m / a + B)).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ k → y < p)).card : ℝ) ≤
        (((Finset.Ioc m (m + B * X)).filter
          (fun v => a ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p)).card : ℝ) := by exact_mod_cast h1
    dsimp only at h2
    linarith
  exact_mod_cast hfinal_real
