import OMAReductions.R_OeisA191004_conjecture_1_R2_H1_R1
import Mathlib

/-!
Proof of `OeisA191004.conjecture_1.R2.H1.R1.H3`.

For `n ≥ 512`, `P q = n - 2q` (odd `n`) or `n - q` (even `n`) is never `2` for `q ≤ n/2`.
Thus every bad term in the convolution sum has either `q` or `P q` a proper prime power.
Normalizing by `(Real.log 2)^2`, we split into three ranges:
- `512 ≤ n < 6000`: exact kernel-checked sum over proper prime powers `≤ 6000`.
- `6000 ≤ n < 2^19`: six monotonicity intervals using `ppSumNat`.
- `n ≥ 2^19`: Costa-Pereira + Chebyshev bound + dyadic induction.
-/

namespace OMA.R_OeisA191004_conjecture_1_R2_H1_R1.H3Proof

open ArithmeticFunction Chebyshev

/- Binary interval checker with O(log len) recursion depth for kernel decide. -/

private def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else if len = 1 then f lo else false
  | _ + 1, _, 0 => true
  | _ + 1, lo, 1 => f lo
  | fuel + 1, lo, len =>
    let half := len / 2
    allRange f fuel lo half && allRange f fuel (lo + half) (len - half)

private lemma allRange_sound (f : ℕ → Bool) :
    ∀ fuel lo len, allRange f fuel lo len = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len h x h1 h2
    unfold allRange at h
    split_ifs at h with h0 h1'
    · omega
    · have : x = lo := by omega
      subst this; exact h
  | succ k ih =>
    intro lo len h x h1 h2
    cases len with
    | zero => omega
    | succ len' =>
      cases len' with
      | zero =>
        have : x = lo := by omega
        subst this; simpa [allRange] using h
      | succ len'' =>
        unfold allRange at h
        simp only [Bool.and_eq_true] at h
        set half := (len'' + 2) / 2
        by_cases hx : x < lo + half
        · exact ih lo half h.1 x h1 hx
        · exact ih (lo + half) (len'' + 2 - half) h.2 x (by omega) (by omega)

/- Elementary log and dyadic helpers -/

private lemma log_two_lt_7_10 : Real.log 2 ≤ (7 : ℝ) / 10 := by
  linarith [Real.log_two_lt_d9]

private lemma log_four_lt_14_10 : Real.log 4 ≤ (14 : ℝ) / 10 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; ring
  rw [h]; linarith [log_two_lt_7_10]

private lemma le_n_div_four_of_nat {n lhs : ℕ} {S : ℝ}
    (hS : 100 * S ≤ (lhs : ℝ) * Real.log 2 ^ 2)
    (hlhs : lhs ≤ 52 * n) :
    S ≤ (n : ℝ) / 4 := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < (6932 : ℝ) / 10000 := by linarith [Real.log_two_lt_d9]
  have hsq : Real.log 2 ^ 2 < ((6932 : ℝ) / 10000) ^ 2 := by nlinarith
  have hlhs' : (lhs : ℝ) ≤ 52 * (n : ℝ) := by exact_mod_cast hlhs
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private lemma log_le_clog2_mul_log2 {x : ℕ} (hx : 1 ≤ x) :
    Real.log (x : ℝ) ≤ (Nat.clog 2 x : ℝ) * Real.log 2 := by
  have hle : (x : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 x) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) x
  have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) hle
  rwa [Real.log_pow] at h

private lemma log_le_of_pow10_le {p lp : ℕ} (hp : 1 ≤ p) (h : p ^ 10 ≤ 2 ^ lp) :
    Real.log (p : ℝ) ≤ (lp : ℝ) * (Real.log 2 / 10) := by
  have hle : (p : ℝ) ^ (10 : ℕ) ≤ (2 : ℝ) ^ lp := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) ^ (10 : ℕ)) hle
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma vonMangoldt_le_log_of_le {x n : ℕ} (hx : x ≤ n) (hn : 1 ≤ n) :
    vonMangoldt x ≤ Real.log (n : ℝ) := by
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  by_cases h0 : x = 0
  · subst h0; simp [hlogn]
  · calc vonMangoldt x ≤ Real.log (x : ℝ) := vonMangoldt_le_log
      _ ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hx)

private lemma vonMangoldt_le_clog2_mul_log2 {x : ℕ} :
    vonMangoldt x ≤ (Nat.clog 2 x : ℝ) * Real.log 2 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · calc vonMangoldt x ≤ Real.log (x : ℝ) := vonMangoldt_le_log
      _ ≤ (Nat.clog 2 x : ℝ) * Real.log 2 := log_le_clog2_mul_log2 (by omega)

/- General error-sum split into proper prime powers -/

private lemma P_ne_two {n q : ℕ} (hn : 512 ≤ n) (hq : q ≤ n / 2) :
    (if n % 2 = 1 then n - 2 * q else n - q) ≠ 2 := by
  split_ifs with h <;> omega

private lemma P_le_n (n q : ℕ) :
    (if n % 2 = 1 then n - 2 * q else n - q) ≤ n := by
  split_ifs <;> omega

private lemma P_inj {n : ℕ} :
    Set.InjOn (fun q => if n % 2 = 1 then n - 2 * q else n - q) (Finset.range (n / 2 + 1) : Set ℕ) := by
  intro a ha b hb heq
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  dsimp only at heq
  split_ifs at heq <;> omega

private lemma error_sum_le_psi_sub_theta {n : ℕ} (hn : 512 ≤ n) :
    let P (q : ℕ) := if n % 2 = 1 then n - 2 * q else n - q
    let good (q : ℕ) := q.Prime ∧ 2 * q ≤ n ∧ (P q).Prime ∧ P q ≠ 2
    let W (q : ℕ) := vonMangoldt q * vonMangoldt (P q)
    (∑ q ∈ Finset.range (n / 2 + 1), if good q then (0 : ℝ) else W q) ≤
      Real.log (n : ℝ) * (ψ (n / 2 : ℕ) - θ (n / 2 : ℕ)) +
      Real.log (n / 2 : ℕ) * (ψ n - θ n) := by
  intro P good W
  let S := Finset.range (n / 2 + 1)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlogn2_nn : 0 ≤ Real.log (n / 2 : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n / 2))
  have hpoint : ∀ q ∈ S,
      (if good q then (0 : ℝ) else W q) ≤
        (if ¬ q.Prime then Real.log (n : ℝ) * vonMangoldt q else 0) +
        (if ¬ (P q).Prime then Real.log (n / 2 : ℕ) * vonMangoldt (P q) else 0) := by
    intro q hq
    have hqle : q ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    by_cases hg : good q
    · rw [if_pos hg]
      have h1 : 0 ≤ if ¬ q.Prime then Real.log (n : ℝ) * vonMangoldt q else 0 := by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg hlogn_nn vonMangoldt_nonneg
      have h2 : 0 ≤ if ¬ (P q).Prime then Real.log (n / 2 : ℕ) * vonMangoldt (P q) else 0 := by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg hlogn2_nn vonMangoldt_nonneg
      linarith
    · rw [if_neg hg]
      have h2q : 2 * q ≤ n := by omega
      have hPne2 : P q ≠ 2 := P_ne_two hn hqle
      have hbad : ¬ q.Prime ∨ ¬ (P q).Prime := by
        by_contra h
        push Not at h
        exact hg ⟨h.1, h2q, h.2, hPne2⟩
      have hW1 : W q ≤ Real.log (n : ℝ) * vonMangoldt q := by
        dsimp only [W]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (vonMangoldt_le_log_of_le (P_le_n n q) (by omega)) vonMangoldt_nonneg
      have hW2 : W q ≤ Real.log (n / 2 : ℕ) * vonMangoldt (P q) := by
        dsimp only [W]
        exact mul_le_mul_of_nonneg_right
          (vonMangoldt_le_log_of_le hqle (by omega)) vonMangoldt_nonneg
      rcases hbad with hnp | hnp
      · rw [if_pos hnp]
        have h2 : 0 ≤ if ¬ (P q).Prime then Real.log (n / 2 : ℕ) * vonMangoldt (P q) else 0 := by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hlogn2_nn vonMangoldt_nonneg
        linarith
      · rw [if_pos hnp]
        have h1 : 0 ≤ if ¬ q.Prime then Real.log (n : ℝ) * vonMangoldt q else 0 := by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hlogn_nn vonMangoldt_nonneg
        linarith
  have hsum_le := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum_le
  have hs1 : (∑ q ∈ S, if ¬ q.Prime then Real.log (n : ℝ) * vonMangoldt q else 0) =
      Real.log (n : ℝ) * (ψ (n / 2 : ℕ) - θ (n / 2 : ℕ)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum, psi_sub_theta_eq_sum_not_prime]
    congr 1
    simp only [Nat.floor_natCast]
    have heq : S.filter (fun q => ¬ q.Prime) =
        insert 0 ((Finset.Ioc 0 (n / 2)).filter (fun q => ¬ q.Prime)) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
      by_cases hx0 : x = 0
      · subst hx0; simp [Nat.not_prime_zero]
      · simp [hx0]; omega
    rw [heq, Finset.sum_insert (by simp)]
    simp
  have hs2 : (∑ q ∈ S, if ¬ (P q).Prime then Real.log (n / 2 : ℕ) * vonMangoldt (P q) else 0) ≤
      Real.log (n / 2 : ℕ) * (ψ n - θ n) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hlogn2_nn
    rw [psi_sub_theta_eq_sum_not_prime]
    simp only [Nat.floor_natCast]
    let T := S.filter (fun q => ¬ (P q).Prime ∧ 0 < P q)
    have hdrop : (∑ q ∈ S.filter (fun q => ¬ (P q).Prime), vonMangoldt (P q)) =
        ∑ q ∈ T, vonMangoldt (P q) := by
      symm
      apply Finset.sum_subset
      · intro q hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩
      · intro q hq hqnT
        have ⟨hqS, hnp⟩ := Finset.mem_filter.mp hq
        have h0 : P q = 0 := by
          by_contra hne
          exact hqnT (Finset.mem_filter.mpr ⟨hqS, hnp, Nat.pos_of_ne_zero hne⟩)
        simp [h0]
    rw [hdrop]
    have himg : T.image P ⊆ (Finset.Ioc 0 n).filter (fun m => ¬ m.Prime) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have ⟨_, hnp, hpos⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpos, P_le_n n q⟩, hnp⟩
    have hsum_img : ∑ m ∈ T.image P, vonMangoldt m = ∑ q ∈ T, vonMangoldt (P q) := by
      apply Finset.sum_image
      intro a ha b hb heq
      exact P_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 heq
    rw [← hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => vonMangoldt_nonneg)
  linarith

/- Range 3: `n ≥ 2^19` via Costa-Pereira + Chebyshev + dyadic induction -/

private lemma two_rpow_one_div_le {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (3 : ℝ) / 2 := by
  have h1 : (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      apply one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (3 : ℝ) / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    norm_num
  exact h1.trans h2

private lemma poly_two_rpow_le {c : ℝ} {e d m0 : ℕ}
    (_hc : 0 ≤ c) (hd : 2 ≤ d) (he : e ≤ 2) (hm0 : 19 ≤ m0)
    (hbase : ((m0 + 1 : ℕ) : ℝ) ^ e * (2 : ℝ) ^ (((m0 + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
      c * (2 : ℝ) ^ m0) :
    ∀ m : ℕ, m0 ≤ m →
      ((m + 1 : ℕ) : ℝ) ^ e * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
        c * (2 : ℝ) ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hk19 : 19 ≤ k := le_trans hm0 hk
    have hstep_pow : (2 : ℝ) ^ (((k + 1 + 1 : ℕ) : ℝ) / (d : ℝ)) =
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (d : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hratio : ((k + 1 + 1 : ℕ) : ℝ) ^ e ≤ ((21 : ℝ) / 20) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ e := by
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlin : ((k + 1 + 1 : ℕ) : ℝ) ≤ ((21 : ℝ) / 20) * ((k + 1 : ℕ) : ℝ) := by
        have hk' : (19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk19
        push_cast; linarith
      have hp := pow_le_pow_left₀ (by positivity) hlin e
      rw [mul_pow] at hp
      have hpow_le : ((21 : ℝ) / 20) ^ e ≤ ((21 : ℝ) / 20) ^ 2 :=
        pow_le_pow_right₀ (by norm_num) he
      exact hp.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
    have h2step : (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (3 : ℝ) / 2 := two_rpow_one_div_le hd
    have hmul : ((k + 1 + 1 : ℕ) : ℝ) ^ e * (2 : ℝ) ^ (((k + 1 + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
        (((21 : ℝ) / 20) ^ 2 * ((3 : ℝ) / 2)) *
          (((k + 1 : ℕ) : ℝ) ^ e * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (d : ℝ))) := by
      rw [hstep_pow]
      have hnn1 : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ e := by positivity
      have hnn2 : 0 ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (d : ℝ)) := by positivity
      have h1 := mul_le_mul hratio (mul_le_mul_of_nonneg_left h2step hnn2)
        (by positivity) (by positivity)
      linarith
    have h2lt : ((21 : ℝ) / 20) ^ 2 * ((3 : ℝ) / 2) ≤ (2 : ℝ) := by norm_num
    calc ((k + 1 + 1 : ℕ) : ℝ) ^ e * (2 : ℝ) ^ (((k + 1 + 1 : ℕ) : ℝ) / (d : ℝ))
        ≤ (((21 : ℝ) / 20) ^ 2 * ((3 : ℝ) / 2)) *
            (((k + 1 : ℕ) : ℝ) ^ e * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (d : ℝ))) := hmul
      _ ≤ 2 * (c * (2 : ℝ) ^ k) :=
        mul_le_mul h2lt ih (by positivity) (by positivity)
      _ = c * (2 : ℝ) ^ (k + 1) := by ring

private lemma two_rpow_div_le_pow {a d b : ℕ} (hd : 0 < d) (h : a ≤ d * b) :
    (2 : ℝ) ^ ((a : ℝ) / (d : ℝ)) ≤ (2 : ℝ) ^ b := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hle : (a : ℝ) / (d : ℝ) ≤ (b : ℝ) := by
    rw [div_le_iff₀ hd']
    have : (a : ℝ) ≤ (d : ℝ) * (b : ℝ) := by exact_mod_cast h
    linarith
  calc (2 : ℝ) ^ ((a : ℝ) / (d : ℝ)) ≤ (2 : ℝ) ^ (b : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    _ = (2 : ℝ) ^ b := Real.rpow_natCast 2 b

private lemma psi_rpow_ub {x : ℝ} {m d : ℕ} (hx1 : 1 ≤ x) (hd : 0 < d)
    (hxle : x ≤ (2 : ℝ) ^ (m : ℝ)) :
    ψ (x ^ (d : ℝ)⁻¹) ≤
      ((14 : ℝ) / 10) * (2 : ℝ) ^ ((m : ℝ) / (d : ℝ)) +
      ((14 : ℝ) / 10) * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / (2 * d : ℕ)) := by
  have hx0 : 0 ≤ x := by linarith
  have h1le : 1 ≤ x ^ (d : ℝ)⁻¹ := Real.one_le_rpow hx1 (by positivity)
  have hpsi := psi_le h1le
  have hle_pow : x ^ (d : ℝ)⁻¹ ≤ (2 : ℝ) ^ ((m : ℝ) / (d : ℝ)) := by
    calc x ^ (d : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (m : ℝ)) ^ (d : ℝ)⁻¹ :=
          Real.rpow_le_rpow hx0 hxle (by positivity)
      _ = (2 : ℝ) ^ ((m : ℝ) * (d : ℝ)⁻¹) := by rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((m : ℝ) / (d : ℝ)) := by rw [div_eq_mul_inv]
  have hsqrt_le : (x ^ (d : ℝ)⁻¹).sqrt ≤ (2 : ℝ) ^ ((m : ℝ) / (2 * d : ℕ)) := by
    rw [Real.sqrt_eq_rpow, one_div]
    calc (x ^ (d : ℝ)⁻¹) ^ (2 : ℝ)⁻¹
        ≤ ((2 : ℝ) ^ ((m : ℝ) / (d : ℝ))) ^ (2 : ℝ)⁻¹ :=
          Real.rpow_le_rpow (by positivity) hle_pow (by positivity)
      _ = (2 : ℝ) ^ (((m : ℝ) / (d : ℝ)) * (2 : ℝ)⁻¹) := by rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((m : ℝ) / (2 * d : ℕ)) := by congr 1; push_cast; ring
  have hlog_le : Real.log (x ^ (d : ℝ)⁻¹) ≤ ((7 : ℝ) / 10) * (m : ℝ) := by
    calc Real.log (x ^ (d : ℝ)⁻¹)
        ≤ Real.log ((2 : ℝ) ^ ((m : ℝ) / (d : ℝ))) :=
          Real.log_le_log (by positivity) hle_pow
      _ = ((m : ℝ) / (d : ℝ)) * Real.log 2 := Real.log_rpow (by norm_num) _
      _ ≤ (m : ℝ) * Real.log 2 := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
          exact div_le_self (Nat.cast_nonneg m) (by exact_mod_cast hd)
      _ ≤ (m : ℝ) * ((7 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left log_two_lt_7_10 (Nat.cast_nonneg m)
      _ = ((7 : ℝ) / 10) * (m : ℝ) := by ring
  have ht1 : Real.log 4 * x ^ (d : ℝ)⁻¹ ≤ ((14 : ℝ) / 10) * (2 : ℝ) ^ ((m : ℝ) / (d : ℝ)) :=
    mul_le_mul log_four_lt_14_10 hle_pow (by positivity) (by norm_num)
  have ht2 : 2 * (x ^ (d : ℝ)⁻¹).sqrt * Real.log (x ^ (d : ℝ)⁻¹) ≤
      ((14 : ℝ) / 10) * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / (2 * d : ℕ)) := by
    have hmul := mul_le_mul hsqrt_le hlog_le (Real.log_nonneg h1le) (by positivity)
    linarith
  linarith

private lemma H3_large {n : ℕ} (hn : 2 ^ 19 ≤ n) :
    let P (q : ℕ) := if n % 2 = 1 then n - 2 * q else n - q
    let good (q : ℕ) := q.Prime ∧ 2 * q ≤ n ∧ (P q).Prime ∧ P q ≠ 2
    let W (q : ℕ) := vonMangoldt q * vonMangoldt (P q)
    (∑ q ∈ Finset.range (n / 2 + 1), if good q then (0 : ℝ) else W q) ≤ (n : ℝ) / 4 := by
  intro P good W
  have h512 : 512 ≤ n := by omega
  have herr := error_sum_le_psi_sub_theta h512
  let m := Nat.log 2 n
  have hm19 : 19 ≤ m := (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr hn
  have h2m_le : (2 : ℝ) ^ m ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  have hlog_n : Real.log (n : ℝ) ≤ ((7 : ℝ) / 10) * ((m + 1 : ℕ) : ℝ) := by
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 1)) := by
          apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
          exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
      _ = ((m + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (m + 1)
      _ ≤ ((m + 1 : ℕ) : ℝ) * ((7 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left log_two_lt_7_10 (Nat.cast_nonneg _)
      _ = ((7 : ℝ) / 10) * ((m + 1 : ℕ) : ℝ) := by ring
  have hlog_n2 : Real.log (n / 2 : ℕ) ≤ ((7 : ℝ) / 10) * ((m + 1 : ℕ) : ℝ) :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 2))
      (by exact_mod_cast (Nat.div_le_self n 2))).trans hlog_n
  have hmono_pp : ψ (n / 2 : ℕ) - θ (n / 2 : ℕ) ≤ ψ (n : ℝ) - θ (n : ℝ) := by
    rw [psi_sub_theta_eq_sum_not_prime, psi_sub_theta_eq_sum_not_prime]
    simp only [Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      have ⟨hI, hnp⟩ := Finset.mem_filter.mp hx
      have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, le_trans h2 (Nat.div_le_self n 2)⟩, hnp⟩
    · intro _ _ _; exact vonMangoldt_nonneg
  have hpp_nn : 0 ≤ ψ (n : ℝ) - θ (n : ℝ) := sub_nonneg.mpr (theta_le_psi _)
  have hpp2_nn : 0 ≤ ψ (n / 2 : ℕ) - θ (n / 2 : ℕ) := sub_nonneg.mpr (theta_le_psi _)
  have hcombine : Real.log (n : ℝ) * (ψ (n / 2 : ℕ) - θ (n / 2 : ℕ)) +
      Real.log (n / 2 : ℕ) * (ψ (n : ℝ) - θ (n : ℝ)) ≤
      2 * ((7 : ℝ) / 10) * ((m + 1 : ℕ) : ℝ) * (ψ (n : ℝ) - θ (n : ℝ)) := by
    have h1 := mul_le_mul hlog_n hmono_pp hpp2_nn (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hlog_n2 hpp_nn
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hcp := psi_sub_theta_le_psi_add_psi_add_psi (n : ℝ)
  have hp2 := psi_rpow_ub hn1 (d := 2) (by norm_num) hn_le
  have hp3 := psi_rpow_ub hn1 (d := 3) (by norm_num) hn_le
  have hp5 := psi_rpow_ub hn1 (d := 5) (by norm_num) hn_le
  have hB2 := poly_two_rpow_le (c := 1 / 20) (e := 1) (d := 2) (m0 := 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h := two_rpow_div_le_pow (a := 20) (d := 2) (b := 10) (by norm_num) (by norm_num)
      norm_num at h ⊢) m hm19
  have hB3 := poly_two_rpow_le (c := 1 / 200) (e := 1) (d := 3) (m0 := 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h := two_rpow_div_le_pow (a := 20) (d := 3) (b := 7) (by norm_num) (by norm_num)
      norm_num at h ⊢; linarith) m hm19
  have hB5 := poly_two_rpow_le (c := 1 / 500) (e := 1) (d := 5) (m0 := 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h := two_rpow_div_le_pow (a := 20) (d := 5) (b := 4) (by norm_num) (by norm_num)
      norm_num at h ⊢) m hm19
  have hB4 := poly_two_rpow_le (c := 1 / 35) (e := 2) (d := 4) (m0 := 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h := two_rpow_div_le_pow (a := 20) (d := 4) (b := 5) (by norm_num) (by norm_num)
      norm_num at h ⊢) m hm19
  have hB6 := poly_two_rpow_le (c := 1 / 80) (e := 2) (d := 6) (m0 := 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h := two_rpow_div_le_pow (a := 20) (d := 6) (b := 4) (by norm_num) (by norm_num)
      norm_num at h ⊢; linarith) m hm19
  have hB10 := poly_two_rpow_le (c := 1 / 300) (e := 2) (d := 10) (m0 := 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h := two_rpow_div_le_pow (a := 20) (d := 10) (b := 2) (by norm_num) (by norm_num)
      norm_num at h ⊢) m hm19
  have hexp_bound : 2 * ((7 : ℝ) / 10) * ((m + 1 : ℕ) : ℝ) * (ψ (n : ℝ) - θ (n : ℝ)) ≤
      (2 : ℝ) ^ m / 4 := by
    have hsum_psi : ψ (n : ℝ) - θ (n : ℝ) ≤
        ((14 : ℝ) / 10) * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) +
          (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 3) +
          (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 5)) +
        ((14 : ℝ) / 10) * ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 4) +
          (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 6) +
          (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 10)) := by
      have h4 : ((2 * 2 : ℕ) : ℝ) = 4 := by norm_num
      have h6 : ((2 * 3 : ℕ) : ℝ) = 6 := by norm_num
      have h10 : ((2 * 5 : ℕ) : ℝ) = 10 := by norm_num
      rw [h4] at hp2; rw [h6] at hp3; rw [h10] at hp5
      push_cast at hp2 hp3 hp5 ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_psi
      (by positivity : (0 : ℝ) ≤ 2 * ((7 : ℝ) / 10) * ((m + 1 : ℕ) : ℝ))
    simp only [Nat.cast_ofNat, pow_one] at hB2 hB3 hB5 hB4 hB6 hB10
    have hrew :
        2 * ((7 : ℝ) / 10) * ((m + 1 : ℕ) : ℝ) *
          (((14 : ℝ) / 10) * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) +
            (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 3) +
            (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 5)) +
          ((14 : ℝ) / 10) * ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 4) +
            (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 6) +
            (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 10))) =
        ((49 : ℝ) / 25) * (
          (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) +
          (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 3)) +
          (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 5)) +
          (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 4)) +
          (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 6)) +
          (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 10))) := by ring
    have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    linarith
  linarith

/- Range 2: `6000 ≤ n < 2^19` via 6 monotonicity intervals -/

private def primes724 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719]

private def primes724L : List (ℕ × ℕ) :=
  [(2, 10), (3, 16), (5, 24), (7, 29), (11, 35), (13, 38), (17, 41), (19, 43), (23, 46), (29, 49),
   (31, 50), (37, 53), (41, 54), (43, 55), (47, 56), (53, 58), (59, 59), (61, 60), (67, 61),
   (71, 62), (73, 62), (79, 64), (83, 64), (89, 65), (97, 66), (101, 67), (103, 67), (107, 68),
   (109, 68), (113, 69), (127, 70), (131, 71), (137, 71), (139, 72), (149, 73), (151, 73),
   (157, 73), (163, 74), (167, 74), (173, 75), (179, 75), (181, 75), (191, 76), (193, 76),
   (197, 77), (199, 77), (211, 78), (223, 79), (227, 79), (229, 79), (233, 79), (239, 80),
   (241, 80), (251, 80), (257, 81), (263, 81), (269, 81), (271, 81), (277, 82), (281, 82),
   (283, 82), (293, 82), (307, 83), (311, 83), (313, 83), (317, 84), (331, 84), (337, 84),
   (347, 85), (349, 85), (353, 85), (359, 85), (367, 86), (373, 86), (379, 86), (383, 86),
   (389, 87), (397, 87), (401, 87), (409, 87), (419, 88), (421, 88), (431, 88), (433, 88),
   (439, 88), (443, 88), (449, 89), (457, 89), (461, 89), (463, 89), (467, 89), (479, 90),
   (487, 90), (491, 90), (499, 90), (503, 90), (509, 90), (521, 91), (523, 91), (541, 91),
   (547, 91), (557, 92), (563, 92), (569, 92), (571, 92), (577, 92), (587, 92), (593, 93),
   (599, 93), (601, 93), (607, 93), (613, 93), (617, 93), (619, 93), (631, 94), (641, 94),
   (643, 94), (647, 94), (653, 94), (659, 94), (661, 94), (673, 94), (677, 95), (683, 95),
   (691, 95), (701, 95), (709, 95), (719, 95)]

private def smallPrimes26 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrimeB26 (x : ℕ) : Bool :=
  decide (2 ≤ x) && smallPrimes26.all (fun d => d * d > x || x % d != 0)

private lemma isPrimeB26_of_prime {x : ℕ} (hx : x.Prime) : isPrimeB26 x = true := by
  unfold isPrimeB26
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne]
  refine ⟨hx.two_le, fun d hd => ?_⟩
  by_cases hgt : x < d * d
  · exact Or.inl hgt
  · right
    push Not at hgt
    have hd2 : 2 ≤ d := by
      have : ∀ p ∈ smallPrimes26, 2 ≤ p := by decide
      exact this d hd
    have hdx : d < x := by nlinarith
    intro hmod
    have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hmod
    rcases hx.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private lemma mem_primes724_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 724) :
    p ∈ primes724 := by
  have hb : isPrimeB26 p = true := isPrimeB26_of_prime hp
  have hall : allRange (fun x => !isPrimeB26 x || decide (x ∈ primes724)) 10 0 725 = true := by
    decide +kernel
  have hok := allRange_sound _ 10 0 725 hall p (Nat.zero_le _) (by omega)
  simp [hb] at hok
  exact hok

set_option maxRecDepth 4000 in
private lemma primes724L_fst : primes724L.map Prod.fst = primes724 := by decide +kernel

set_option maxRecDepth 4000 in
private lemma primes724L_spec :
    ∀ e ∈ primes724L, 1 ≤ e.1 ∧ e.1 ^ 10 ≤ 2 ^ e.2 := by decide +kernel

private lemma primes724_ge2 : ∀ q ∈ primes724, 2 ≤ q := by decide +kernel

set_option maxRecDepth 4000 in
private lemma primes724_nodup : primes724.Nodup := by decide +kernel

private def logSub1B (p U : ℕ) : ℕ :=
  if U < p * p then 0
  else if U < p ^ 3 then 1 else if U < p ^ 4 then 2 else if U < p ^ 5 then 3
  else if U < p ^ 6 then 4 else if U < p ^ 7 then 5 else if U < p ^ 8 then 6
  else if U < p ^ 9 then 7 else if U < p ^ 10 then 8 else if U < p ^ 11 then 9
  else if U < p ^ 12 then 10 else if U < p ^ 13 then 11 else if U < p ^ 14 then 12
  else if U < p ^ 15 then 13 else if U < p ^ 16 then 14 else if U < p ^ 17 then 15
  else if U < p ^ 18 then 16 else if U < p ^ 19 then 17 else 18

private lemma log_sub_one_le_logSub1B {p U : ℕ} (hp : 1 < p) (hU : U ≤ 2 ^ 19) :
    Nat.log p U - 1 ≤ logSub1B p U := by
  have hbound : ∀ k : ℕ, 0 < k → U < p ^ k → Nat.log p U - 1 ≤ k - 2 := fun k hk hlt => by
    by_cases hU0 : U = 0
    · subst hU0; simp
    · have := (Nat.log_lt_iff_lt_pow hp hU0).mpr hlt; omega
  unfold logSub1B
  by_cases h2 : U < p * p
  · rw [if_pos h2]; exact hbound 2 (by norm_num) (by simpa [sq] using h2)
  rw [if_neg h2]
  by_cases h3 : U < p ^ 3
  · rw [if_pos h3]; exact hbound 3 (by norm_num) h3
  rw [if_neg h3]
  by_cases h4 : U < p ^ 4
  · rw [if_pos h4]; exact hbound 4 (by norm_num) h4
  rw [if_neg h4]
  by_cases h5 : U < p ^ 5
  · rw [if_pos h5]; exact hbound 5 (by norm_num) h5
  rw [if_neg h5]
  by_cases h6 : U < p ^ 6
  · rw [if_pos h6]; exact hbound 6 (by norm_num) h6
  rw [if_neg h6]
  by_cases h7 : U < p ^ 7
  · rw [if_pos h7]; exact hbound 7 (by norm_num) h7
  rw [if_neg h7]
  by_cases h8 : U < p ^ 8
  · rw [if_pos h8]; exact hbound 8 (by norm_num) h8
  rw [if_neg h8]
  by_cases h9 : U < p ^ 9
  · rw [if_pos h9]; exact hbound 9 (by norm_num) h9
  rw [if_neg h9]
  by_cases h10 : U < p ^ 10
  · rw [if_pos h10]; exact hbound 10 (by norm_num) h10
  rw [if_neg h10]
  by_cases h11 : U < p ^ 11
  · rw [if_pos h11]; exact hbound 11 (by norm_num) h11
  rw [if_neg h11]
  by_cases h12 : U < p ^ 12
  · rw [if_pos h12]; exact hbound 12 (by norm_num) h12
  rw [if_neg h12]
  by_cases h13 : U < p ^ 13
  · rw [if_pos h13]; exact hbound 13 (by norm_num) h13
  rw [if_neg h13]
  by_cases h14 : U < p ^ 14
  · rw [if_pos h14]; exact hbound 14 (by norm_num) h14
  rw [if_neg h14]
  by_cases h15 : U < p ^ 15
  · rw [if_pos h15]; exact hbound 15 (by norm_num) h15
  rw [if_neg h15]
  by_cases h16 : U < p ^ 16
  · rw [if_pos h16]; exact hbound 16 (by norm_num) h16
  rw [if_neg h16]
  by_cases h17 : U < p ^ 17
  · rw [if_pos h17]; exact hbound 17 (by norm_num) h17
  rw [if_neg h17]
  by_cases h18 : U < p ^ 18
  · rw [if_pos h18]; exact hbound 18 (by norm_num) h18
  rw [if_neg h18]
  by_cases h19 : U < p ^ 19
  · rw [if_pos h19]; exact hbound 19 (by norm_num) h19
  rw [if_neg h19]
  exact hbound 20 (by norm_num) (lt_of_le_of_lt hU (lt_of_lt_of_le (by norm_num : 2 ^ 19 < 2 ^ 20) (Nat.pow_le_pow_left hp 20)))

private def ppSumNat (U : ℕ) : ℕ :=
  primes724L.foldl (fun acc e => acc + logSub1B e.1 U * e.2) 0

private lemma foldl_sum_eq (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (acc : ℕ) :
    l.foldl (fun a e => a + f e) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma psi_sub_theta_le_ppSumNat {U : ℕ} (hU : U ≤ 2 ^ 19) :
    ψ (U : ℝ) - θ (U : ℝ) ≤ (ppSumNat U : ℝ) * (Real.log 2 / 10) := by
  rw [psi_eq_sum_mul_log_prime U, theta_eq_sum_primesLE_log U, ← Finset.sum_sub_distrib]
  have hsub : ∑ p ∈ Nat.primesLE U, ((p.log U : ℝ) * Real.log (p : ℝ) - Real.log (p : ℝ)) =
      ∑ p ∈ Nat.primesLE (Nat.sqrt U), ((Nat.log p U - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hsubset : Nat.primesLE (Nat.sqrt U) ⊆ Nat.primesLE U := by
      intro p hp
      simp only [Nat.primesLE_eq_filter_Icc_zero, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.sqrt_le_self U)⟩, hp.2⟩
    symm
    calc ∑ p ∈ Nat.primesLE (Nat.sqrt U), ((Nat.log p U - 1 : ℕ) : ℝ) * Real.log (p : ℝ)
        = ∑ p ∈ Nat.primesLE (Nat.sqrt U), ((p.log U : ℝ) * Real.log (p : ℝ) - Real.log (p : ℝ)) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp only [Nat.primesLE_eq_filter_Icc_zero, Finset.mem_filter, Finset.mem_Icc] at hp
          have hsq : p * p ≤ U := Nat.le_sqrt.mp hp.1.2
          have hU0 : U ≠ 0 := by
            have := hp.2.pos; nlinarith
          have h2le : 2 ≤ p.log U :=
            (Nat.le_log_iff_pow_le hp.2.one_lt hU0).mpr (by simpa [sq] using hsq)
          have hsub_cast : ((Nat.log p U - 1 : ℕ) : ℝ) = (p.log U : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ p.log U)]; simp
          rw [hsub_cast]; ring
      _ = ∑ p ∈ Nat.primesLE U, ((p.log U : ℝ) * Real.log (p : ℝ) - Real.log (p : ℝ)) := by
          apply Finset.sum_subset hsubset
          intro p hp hpnot
          simp only [Nat.primesLE_eq_filter_Icc_zero, Finset.mem_filter, Finset.mem_Icc] at hp hpnot
          have hgt : Nat.sqrt U < p := by
            by_contra hle; exact hpnot ⟨⟨hp.1.1, Nat.le_of_not_lt hle⟩, hp.2⟩
          have hp2 : U < p * p := Nat.sqrt_lt.mp hgt
          have hlog_le : p.log U ≤ 1 := by
            by_contra h2
            have : p ^ 2 ≤ U := (Nat.le_log_iff_pow_le hp.2.one_lt (by omega : U ≠ 0)).mp (by omega)
            rw [sq] at this; omega
          have h1le : 1 ≤ p.log U :=
            (Nat.le_log_iff_pow_le hp.2.one_lt (by omega : U ≠ 0)).mpr (by simpa using hp.1.2)
          have heq1 : p.log U = 1 := by omega
          simp [heq1]
  rw [hsub]
  have hsqrt_le : Nat.sqrt U ≤ 724 := by
    have : U < 725 * 725 := by omega
    exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr this)
  have hmem_sub : Nat.primesLE (Nat.sqrt U) ⊆ (primes724L.map Prod.fst).toFinset := by
    intro p hp
    simp only [Nat.primesLE_eq_filter_Icc_zero, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [primes724L_fst, List.mem_toFinset]
    exact mem_primes724_of_prime hp.2 (le_trans hp.1.2 hsqrt_le)
  have h1 : ∑ p ∈ Nat.primesLE (Nat.sqrt U), ((Nat.log p U - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ (primes724L.map Prod.fst).toFinset,
        ((Nat.log p U - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hmem_sub
    intro p hp _
    rw [primes724L_fst, List.mem_toFinset] at hp
    have hge2 : 2 ≤ p := primes724_ge2 p hp
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)))
  have hnd : (primes724L.map Prod.fst).Nodup := by rw [primes724L_fst]; exact primes724_nodup
  have h2 : ∑ p ∈ (primes724L.map Prod.fst).toFinset,
        ((Nat.log p U - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ((primes724L.map (fun e => logSub1B e.1 U * e.2)).sum : ℝ) * (Real.log 2 / 10) := by
    rw [List.sum_toFinset _ hnd, List.map_map]
    have hlist : ∀ l : List (ℕ × ℕ),
        (∀ e ∈ l, 2 ≤ e.1 ∧ e.1 ^ 10 ≤ 2 ^ e.2) →
        (l.map (fun e => ((Nat.log e.1 U - 1 : ℕ) : ℝ) * Real.log (e.1 : ℝ))).sum ≤
        (l.map (fun e => ((logSub1B e.1 U * e.2 : ℕ) : ℝ) * (Real.log 2 / 10))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        have ⟨he2, he10⟩ := hl e (List.mem_cons_self ..)
        have hlog_le : ((Nat.log e.1 U - 1 : ℕ) : ℝ) ≤ (logSub1B e.1 U : ℝ) := by
          exact_mod_cast log_sub_one_le_logSub1B (by omega : 1 < e.1) hU
        have hhead : ((Nat.log e.1 U - 1 : ℕ) : ℝ) * Real.log (e.1 : ℝ) ≤
            ((logSub1B e.1 U * e.2 : ℕ) : ℝ) * (Real.log 2 / 10) := by
          push_cast
          rw [mul_assoc]
          exact mul_le_mul hlog_le (log_le_of_pow10_le (by omega) he10)
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ e.1))) (Nat.cast_nonneg _)
        exact add_le_add hhead (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
    have hres := hlist primes724L (fun e he => by
      have hge2 : 2 ≤ e.1 := primes724_ge2 e.1 (by
        rw [← primes724L_fst]; exact List.mem_map_of_mem he)
      exact ⟨hge2, (primes724L_spec e he).2⟩)
    have hrhs : (primes724L.map (fun e => ((logSub1B e.1 U * e.2 : ℕ) : ℝ) * (Real.log 2 / 10))).sum =
        ((primes724L.map (fun e => logSub1B e.1 U * e.2)).sum : ℝ) * (Real.log 2 / 10) := by
      rw [Nat.cast_list_sum, List.sum_map_mul_right, List.map_map]; rfl
    exact hres.trans_eq hrhs
  have hfold : ppSumNat U = (primes724L.map (fun e => logSub1B e.1 U * e.2)).sum := by
    unfold ppSumNat
    simpa using foldl_sum_eq primes724L (fun e => logSub1B e.1 U * e.2) 0
  rw [hfold]
  exact h1.trans h2

private lemma H3_interval {L U l1 l2 : ℕ} (hL512 : 512 ≤ L) (hU : U ≤ 2 ^ 19)
    (hl1 : U ^ 10 ≤ 2 ^ l1) (hl2 : (U / 2) ^ 10 ≤ 2 ^ l2)
    (hcheck : l1 * ppSumNat (U / 2) + l2 * ppSumNat U ≤ 52 * L)
    {n : ℕ} (hnL : L ≤ n) (hnU : n ≤ U) :
    let P (q : ℕ) := if n % 2 = 1 then n - 2 * q else n - q
    let good (q : ℕ) := q.Prime ∧ 2 * q ≤ n ∧ (P q).Prime ∧ P q ≠ 2
    let W (q : ℕ) := vonMangoldt q * vonMangoldt (P q)
    (∑ q ∈ Finset.range (n / 2 + 1), if good q then (0 : ℝ) else W q) ≤ (n : ℝ) / 4 := by
  intro P good W
  have herr := error_sum_le_psi_sub_theta (le_trans hL512 hnL)
  have hlog1 : Real.log (n : ℝ) ≤ (l1 : ℝ) * (Real.log 2 / 10) :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnU)).trans
      (log_le_of_pow10_le (by omega) hl1)
  have hlog2 : Real.log (n / 2 : ℕ) ≤ (l2 : ℝ) * (Real.log 2 / 10) :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 2))
      (by exact_mod_cast (Nat.div_le_div_right hnU))).trans
      (log_le_of_pow10_le (by omega) hl2)
  have hpp1 : ψ (n / 2 : ℕ) - θ (n / 2 : ℕ) ≤ (ppSumNat (U / 2) : ℝ) * (Real.log 2 / 10) := by
    have hm : ψ (n / 2 : ℕ) - θ (n / 2 : ℕ) ≤ ψ (U / 2 : ℕ) - θ (U / 2 : ℕ) := by
      rw [psi_sub_theta_eq_sum_not_prime, psi_sub_theta_eq_sum_not_prime]
      simp only [Nat.floor_natCast]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        have ⟨hI, hnp⟩ := Finset.mem_filter.mp hx
        have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hI
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨h1, le_trans h2 (Nat.div_le_div_right hnU)⟩, hnp⟩
      · intro _ _ _; exact vonMangoldt_nonneg
    exact hm.trans (psi_sub_theta_le_ppSumNat (by omega))
  have hpp2 : ψ (n : ℝ) - θ (n : ℝ) ≤ (ppSumNat U : ℝ) * (Real.log 2 / 10) := by
    have hm : ψ (n : ℝ) - θ (n : ℝ) ≤ ψ (U : ℝ) - θ (U : ℝ) := by
      rw [psi_sub_theta_eq_sum_not_prime, psi_sub_theta_eq_sum_not_prime]
      simp only [Nat.floor_natCast]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        have ⟨hI, hnp⟩ := Finset.mem_filter.mp hx
        have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hI
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, le_trans h2 hnU⟩, hnp⟩
      · intro _ _ _; exact vonMangoldt_nonneg
    exact hm.trans (psi_sub_theta_le_ppSumNat hU)
  have ht1 := mul_le_mul hlog1 hpp1 (sub_nonneg.mpr (theta_le_psi _)) (by positivity)
  have ht2 := mul_le_mul hlog2 hpp2 (sub_nonneg.mpr (theta_le_psi _)) (by positivity)
  apply le_n_div_four_of_nat (lhs := l1 * ppSumNat (U / 2) + l2 * ppSumNat U) _
    (le_trans hcheck (Nat.mul_le_mul_left 52 hnL))
  push_cast
  linarith

private lemma H3_mid_check1 : 128 * ppSumNat (6888 / 2) + 118 * ppSumNat 6888 ≤ 52 * 6000 := by decide +kernel
private lemma H3_mid_check2 : 132 * ppSumNat (8977 / 2) + 122 * ppSumNat 8977 ≤ 52 * 6889 := by decide +kernel
private lemma H3_mid_check3 : 137 * ppSumNat (13121 / 2) + 127 * ppSumNat 13121 ≤ 52 * 8978 := by decide +kernel
private lemma H3_mid_check4 : 147 * ppSumNat (25537 / 2) + 137 * ppSumNat 25537 ≤ 52 * 13122 := by decide +kernel
private lemma H3_mid_check5 : 163 * ppSumNat (80088 / 2) + 153 * ppSumNat 80088 ≤ 52 * 25538 := by decide +kernel
private lemma H3_mid_check6 : 190 * ppSumNat (524288 / 2) + 180 * ppSumNat 524288 ≤ 52 * 80089 := by decide +kernel

private lemma H3_mid {n : ℕ} (hlo : 6000 ≤ n) (hhi : n < 2 ^ 19) :
    let P (q : ℕ) := if n % 2 = 1 then n - 2 * q else n - q
    let good (q : ℕ) := q.Prime ∧ 2 * q ≤ n ∧ (P q).Prime ∧ P q ≠ 2
    let W (q : ℕ) := vonMangoldt q * vonMangoldt (P q)
    (∑ q ∈ Finset.range (n / 2 + 1), if good q then (0 : ℝ) else W q) ≤ (n : ℝ) / 4 := by
  by_cases h1 : n ≤ 6888
  · exact H3_interval (L := 6000) (U := 6888) (l1 := 128) (l2 := 118)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) H3_mid_check1 hlo h1
  by_cases h2 : n ≤ 8977
  · exact H3_interval (L := 6889) (U := 8977) (l1 := 132) (l2 := 122)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) H3_mid_check2 (by omega) h2
  by_cases h3 : n ≤ 13121
  · exact H3_interval (L := 8978) (U := 13121) (l1 := 137) (l2 := 127)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) H3_mid_check3 (by omega) h3
  by_cases h4 : n ≤ 25537
  · exact H3_interval (L := 13122) (U := 25537) (l1 := 147) (l2 := 137)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) H3_mid_check4 (by omega) h4
  by_cases h5 : n ≤ 80088
  · exact H3_interval (L := 25538) (U := 80088) (l1 := 163) (l2 := 153)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) H3_mid_check5 (by omega) h5
  · exact H3_interval (L := 80089) (U := 524288) (l1 := 190) (l2 := 180)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) H3_mid_check6 (by omega) (by omega)

/- Range 1: `512 ≤ n < 6000` via exact proper-prime-power check -/

private def smallPrimes77 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def isPrimeB77 (x : ℕ) : Bool :=
  decide (2 ≤ x) && smallPrimes77.all (fun d => d * d > x || x % d != 0)

private lemma isPrimeB77_of_prime {x : ℕ} (hx : x.Prime) : isPrimeB77 x = true := by
  unfold isPrimeB77
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne]
  refine ⟨hx.two_le, fun d hd => ?_⟩
  by_cases hgt : x < d * d
  · exact Or.inl hgt
  · right
    push Not at hgt
    have hd2 : 2 ≤ d := (by decide : ∀ p ∈ smallPrimes77, 2 ≤ p) d hd
    have hdx : d < x := by nlinarith
    intro hmod
    have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hmod
    rcases hx.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private def primeMask : ℕ :=
  0x8200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private lemma testBit_primeMask_of_prime {x : ℕ} (hx : x.Prime) (hlt : x < 6000) :
    primeMask.testBit x = true := by
  have h1 := isPrimeB77_of_prime hx
  have h2 : allRange (fun k => !isPrimeB77 k || primeMask.testBit k) 13 0 6000 = true := by
    decide +kernel
  have hok := allRange_sound _ 13 0 6000 h2 x (Nat.zero_le _) (by omega)
  simp [h1] at hok
  exact hok

private def ppList : List (ℕ × ℕ × ℕ) :=
  [(4, 2, 10), (8, 2, 10), (9, 3, 16), (16, 2, 10), (25, 5, 24), (27, 3, 16), (32, 2, 10),
   (49, 7, 29), (64, 2, 10), (81, 3, 16), (121, 11, 35), (125, 5, 24), (128, 2, 10),
   (169, 13, 38), (243, 3, 16), (256, 2, 10), (289, 17, 41), (343, 7, 29), (361, 19, 43),
   (512, 2, 10), (529, 23, 46), (625, 5, 24), (729, 3, 16), (841, 29, 49), (961, 31, 50),
   (1024, 2, 10), (1331, 11, 35), (1369, 37, 53), (1681, 41, 54), (1849, 43, 55), (2048, 2, 10),
   (2187, 3, 16), (2197, 13, 38), (2209, 47, 56), (2401, 7, 29), (2809, 53, 58), (3125, 5, 24),
   (3481, 59, 59), (3721, 61, 60), (4096, 2, 10), (4489, 67, 61), (4913, 17, 41), (5041, 71, 62),
   (5329, 73, 62)]

private def ppL2 : ℕ → ℕ
  | 4 => 10 | 8 => 10 | 9 => 16 | 16 => 10 | 25 => 24 | 27 => 16 | 32 => 10
  | 49 => 29 | 64 => 10 | 81 => 16 | 121 => 35 | 125 => 24 | 128 => 10
  | 169 => 38 | 243 => 16 | 256 => 10 | 289 => 41 | 343 => 29 | 361 => 43
  | 512 => 10 | 529 => 46 | 625 => 24 | 729 => 16 | 841 => 49 | 961 => 50
  | 1024 => 10 | 1331 => 35 | 1369 => 53 | 1681 => 54 | 1849 => 55 | 2048 => 10
  | 2187 => 16 | 2197 => 38 | 2209 => 56 | 2401 => 29 | 2809 => 58 | 3125 => 24
  | 3481 => 59 | 3721 => 60 | 4096 => 10 | 4489 => 61 | 4913 => 41 | 5041 => 62
  | 5329 => 62 | _ => 0

private lemma ppList_spec :
    ∀ e ∈ ppList, 1 ≤ e.2.1 ∧ e.2.1 ^ 10 ≤ 2 ^ e.2.2 ∧ ppL2 e.1 = e.2.2 := by decide

private lemma ppList_nodup : (ppList.map Prod.fst).Nodup := by decide

private lemma mem_ppList_of_primePow_not_prime {m : ℕ} (hm : IsPrimePow m)
    (hnp : ¬ m.Prime) (hlt : m < 6000) :
    ∃ p lp, (m, p, lp) ∈ ppList ∧ p.Prime ∧ p ^ 10 ≤ 2 ^ lp ∧
      vonMangoldt m = Real.log (p : ℝ) := by
  obtain ⟨p, k, hp_pr, hk_pos, hpow⟩ := hm
  have hp : p.Prime := Nat.prime_iff.mpr hp_pr
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by omega
    subst hk1
    rw [pow_one] at hpow
    exact hnp (hpow ▸ hp)
  have hpsq : p * p < 6000 := by
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      _ = m := hpow
      _ < 6000 := hlt
  have hp77 : p ≤ 77 := by nlinarith
  have hpmem : p ∈ smallPrimes77 := by
    have : ∀ q ∈ List.range 78, isPrimeB77 q = true → q ∈ smallPrimes77 := by decide
    exact this p (List.mem_range.mpr (by omega)) (isPrimeB77_of_prime hp)
  have hk12 : k ≤ 12 := by
    by_contra h
    have h2 : 2 ^ 13 ≤ p ^ k :=
      le_trans (Nat.pow_le_pow_left hp.two_le 13) (Nat.pow_le_pow_right hp.pos (by omega))
    norm_num at h2; omega
  have hmem_ex : ∀ q ∈ smallPrimes77, ∀ j ∈ List.range 13, 2 ≤ j → q ^ j < 6000 →
      ppList.any (fun e => e.1 == q ^ j && e.2.1 == q && decide (q ^ 10 ≤ 2 ^ e.2.2)) = true := by
    decide
  have hok := hmem_ex p hpmem k (List.mem_range.mpr (by omega)) hk2 (hpow ▸ hlt)
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨m', p', lp⟩, hmem, ⟨hm', hp'⟩, hlp⟩ := hok
  dsimp only at hm' hp' hlp
  rw [hm', hp', hpow] at hmem
  exact ⟨p, lp, hmem, hp, hlp, by
    rw [← hpow, vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp]⟩

private lemma vonMangoldt_le_ppL2 {m : ℕ} (hlt : m < 6000) (hnp : ¬ m.Prime) :
    vonMangoldt m ≤ (ppL2 m : ℝ) * (Real.log 2 / 10) := by
  by_cases hpow : IsPrimePow m
  · obtain ⟨p, lp, hmem, hp, hlp, hvm⟩ := mem_ppList_of_primePow_not_prime hpow hnp hlt
    rw [hvm, (ppList_spec _ hmem).2.2]
    exact log_le_of_pow10_le hp.pos hlp
  · rw [vonMangoldt_eq_zero_iff.mpr hpow]
    positivity

private lemma ppList_lt6000 : ∀ e ∈ ppList, e.1 < 6000 := by decide
private lemma ppList_not_prime : ∀ e ∈ ppList, isPrimeB77 e.1 = false := by decide
private lemma ppList_lp_pos : ∀ e ∈ ppList, 0 < e.2.2 := by decide

private lemma ppL2_mem_of_ne_zero {x : ℕ} (hx : x < 6000) (h : ppL2 x ≠ 0) :
    ∃ e ∈ ppList, e.1 = x := by
  have hall : allRange (fun k => ppL2 k == 0 || ppList.any (fun e => e.1 == k)) 13 0 6000 = true := by
    decide +kernel
  have hok := allRange_sound _ 13 0 6000 hall x (Nat.zero_le _) hx
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hok
  rcases hok with h0 | ⟨e, he, hxeq⟩
  · exact absurd h0 h
  · exact ⟨e, he, hxeq⟩

private def clog2B (x : ℕ) : ℕ :=
  if x ≤ 1 then 0 else if x ≤ 2 then 1 else if x ≤ 4 then 2 else if x ≤ 8 then 3
  else if x ≤ 16 then 4 else if x ≤ 32 then 5 else if x ≤ 64 then 6
  else if x ≤ 128 then 7 else if x ≤ 256 then 8 else if x ≤ 512 then 9
  else if x ≤ 1024 then 10 else if x ≤ 2048 then 11 else if x ≤ 4096 then 12
  else 13

private lemma le_two_pow_clog2B {x : ℕ} (hx : x < 6000) : x ≤ 2 ^ clog2B x := by
  unfold clog2B
  by_cases h0 : x ≤ 1; · rw [if_pos h0]; omega
  rw [if_neg h0]
  by_cases h1 : x ≤ 2; · rw [if_pos h1]; omega
  rw [if_neg h1]
  by_cases h2 : x ≤ 4; · rw [if_pos h2]; omega
  rw [if_neg h2]
  by_cases h3 : x ≤ 8; · rw [if_pos h3]; omega
  rw [if_neg h3]
  by_cases h4 : x ≤ 16; · rw [if_pos h4]; omega
  rw [if_neg h4]
  by_cases h5 : x ≤ 32; · rw [if_pos h5]; omega
  rw [if_neg h5]
  by_cases h6 : x ≤ 64; · rw [if_pos h6]; omega
  rw [if_neg h6]
  by_cases h7 : x ≤ 128; · rw [if_pos h7]; omega
  rw [if_neg h7]
  by_cases h8 : x ≤ 256; · rw [if_pos h8]; omega
  rw [if_neg h8]
  by_cases h9 : x ≤ 512; · rw [if_pos h9]; omega
  rw [if_neg h9]
  by_cases h10 : x ≤ 1024; · rw [if_pos h10]; omega
  rw [if_neg h10]
  by_cases h11 : x ≤ 2048; · rw [if_pos h11]; omega
  rw [if_neg h11]
  by_cases h12 : x ≤ 4096; · rw [if_pos h12]; omega
  rw [if_neg h12]
  norm_num; omega

private lemma vonMangoldt_le_clog2B {x : ℕ} (hx : x < 6000) :
    vonMangoldt x ≤ (clog2B x : ℝ) * Real.log 2 := by
  by_cases h0 : x = 0
  · subst h0; simp [clog2B]
  · calc vonMangoldt x ≤ Real.log (x : ℝ) := vonMangoldt_le_log
      _ ≤ Real.log ((2 : ℝ) ^ clog2B x) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < x))
            (by exact_mod_cast le_two_pow_clog2B hx)
      _ = (clog2B x : ℝ) * Real.log 2 := Real.log_pow 2 _

private def ppMask : ℕ :=
  0x200000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000200200800000000000000000000000000000000010000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000200000000080000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000200000000000000000000000000020000000000000000000000000200000000000000000000000200010000000000000000000000000000000000000200008000000000000200000001000800000000000000000200000000012200000000020001000200010a010310

private lemma ppMask_iff_ppL2 {x : ℕ} (hx : x < 6000) :
    ppMask.testBit x = decide (ppL2 x ≠ 0) := by
  have hall : allRange (fun k => ppMask.testBit k == decide (ppL2 k ≠ 0)) 13 0 6000 = true := by
    decide +kernel
  exact beq_iff_eq.mp (allRange_sound _ 13 0 6000 hall x (Nat.zero_le _) hx)

private lemma pair_weight_le {m p lp : ℕ} (hmem : (m, p, lp) ∈ ppList) {x : ℕ} (hx : x < 6000) :
    100 * (vonMangoldt m * vonMangoldt x) ≤
      ((if ppMask.testBit x then lp * ppL2 x
        else if primeMask.testBit x then 10 * (lp * clog2B x)
        else 0 : ℕ) : ℝ) * Real.log 2 ^ 2 := by
  have hmask := ppMask_iff_ppL2 hx
  have ⟨_, _, hppL2⟩ := ppList_spec _ hmem
  have hvm_m : vonMangoldt m ≤ (lp : ℝ) * (Real.log 2 / 10) := by
    have hmp : ¬ m.Prime := by
      intro hpr
      have := isPrimeB77_of_prime hpr
      rw [ppList_not_prime _ hmem] at this
      contradiction
    have h1 := vonMangoldt_le_ppL2 (ppList_lt6000 _ hmem) hmp
    rwa [hppL2] at h1
  by_cases hxpp : ppMask.testBit x = true
  · rw [if_pos hxpp]
    have hne0 : ppL2 x ≠ 0 := decide_eq_true_eq.mp (hmask.symm.trans hxpp)
    have hxnp : ¬ x.Prime := by
      obtain ⟨e, he, rfl⟩ := ppL2_mem_of_ne_zero hx hne0
      intro hpr
      have := isPrimeB77_of_prime hpr
      rw [ppList_not_prime e he] at this
      contradiction
    have hvm_x := vonMangoldt_le_ppL2 hx hxnp
    have hmul := mul_le_mul hvm_m hvm_x vonMangoldt_nonneg (by positivity)
    push_cast; linarith
  · rw [if_neg hxpp]
    by_cases hxb : primeMask.testBit x = true
    · rw [if_pos hxb]
      have hvm_x := vonMangoldt_le_clog2B hx
      have hmul := mul_le_mul hvm_m hvm_x vonMangoldt_nonneg (by positivity)
      push_cast; linarith
    · rw [if_neg hxb]
      have hxnp : ¬ x.Prime := fun hpr => hxb (testBit_primeMask_of_prime hpr hx)
      have hnotpow : ¬ IsPrimePow x := by
        intro hpow
        obtain ⟨px, lpx, hmemx, _, _, _⟩ := mem_ppList_of_primePow_not_prime hpow hxnp hx
        have hpos : 0 < lpx := ppList_lp_pos _ hmemx
        have hpp_eq : ppL2 x = lpx := (ppList_spec _ hmemx).2.2
        have htb : ppMask.testBit x = true := by
          rw [hmask, decide_eq_true_eq, hpp_eq]; omega
        exact hxpp htb
      rw [vonMangoldt_eq_zero_iff.mpr hnotpow, mul_zero, mul_zero]
      simp

private def term1 (n : ℕ) (e : ℕ × ℕ × ℕ) : ℕ :=
  if e.1 ≤ n / 2 then
    let x := if n % 2 = 1 then n - 2 * e.1 else n - e.1
    if ppMask.testBit x then e.2.2 * ppL2 x
    else if primeMask.testBit x then 10 * (e.2.2 * clog2B x)
    else 0
  else 0

private def term2 (n : ℕ) (e : ℕ × ℕ × ℕ) : ℕ :=
  if e.1 < n then
    if n % 2 = 1 then
      if e.1 % 2 = 1 then
        let q := (n - e.1) / 2
        if primeMask.testBit q then 10 * (e.2.2 * clog2B q) else 0
      else 0
    else
      if (n + 1) / 2 ≤ e.1 then
        let q := n - e.1
        if primeMask.testBit q then 10 * (e.2.2 * clog2B q) else 0
      else 0
  else 0

private def smallLHS (n : ℕ) : ℕ :=
  ppList.foldl (fun acc e => acc + term1 n e + term2 n e) 0

private lemma smallLHS_eq (n : ℕ) :
    smallLHS n = (ppList.map (term1 n)).sum + (ppList.map (term2 n)).sum := by
  unfold smallLHS
  have h : ∀ l : List (ℕ × ℕ × ℕ), ∀ acc : ℕ,
      l.foldl (fun a e => a + term1 n e + term2 n e) acc =
        acc + (l.map (term1 n)).sum + (l.map (term2 n)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  simpa using h ppList 0

private lemma small_check_0 :
    allRange (fun n => decide (smallLHS n ≤ 52 * n)) 11 512 1500 = true := by decide +kernel
private lemma small_check_1 :
    allRange (fun n => decide (smallLHS n ≤ 52 * n)) 11 2012 2000 = true := by decide +kernel
private lemma small_check_2 :
    allRange (fun n => decide (smallLHS n ≤ 52 * n)) 11 4012 1988 = true := by decide +kernel

private lemma sum_filter_map_le {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hx := hf x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; linarith

private lemma term2_eq_of_cond {n : ℕ} {e : ℕ × ℕ × ℕ}
    (hlt : e.1 < n)
    (hpar : if n % 2 = 1 then e.1 % 2 = 1 else (n + 1) / 2 ≤ e.1)
    (htb : primeMask.testBit (if n % 2 = 1 then (n - e.1) / 2 else n - e.1) = true) :
    term2 n e = 10 * (e.2.2 * clog2B (if n % 2 = 1 then (n - e.1) / 2 else n - e.1)) := by
  unfold term2
  rw [if_pos hlt]
  by_cases hodd : n % 2 = 1
  · rw [if_pos hodd] at hpar htb ⊢
    rw [if_pos hpar, if_pos htb]
    simp [hodd]
  · rw [if_neg hodd] at hpar htb ⊢
    rw [if_pos hpar, if_pos htb]
    simp [hodd]

private lemma hs2_term_le {n : ℕ} (hhi : n < 6000) {e : ℕ × ℕ × ℕ}
    (hmem : e ∈ ppList) (hlt : e.1 < n)
    (hpar : if n % 2 = 1 then e.1 % 2 = 1 else (n + 1) / 2 ≤ e.1)
    (htb : primeMask.testBit (if n % 2 = 1 then (n - e.1) / 2 else n - e.1) = true) :
    100 * (vonMangoldt e.1 * vonMangoldt (if n % 2 = 1 then (n - e.1) / 2 else n - e.1)) ≤
      (term2 n e : ℝ) * Real.log 2 ^ 2 := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hvm_m : vonMangoldt e.1 ≤ (e.2.2 : ℝ) * (Real.log 2 / 10) := by
    have hmp : ¬ e.1.Prime := by
      intro hpr'
      have := isPrimeB77_of_prime hpr'
      rw [ppList_not_prime e hmem] at this
      contradiction
    have h1 := vonMangoldt_le_ppL2 (ppList_lt6000 e hmem) hmp
    rwa [(ppList_spec e hmem).2.2] at h1
  have hqlt : (if n % 2 = 1 then (n - e.1) / 2 else n - e.1) < 6000 := by
    split_ifs <;> omega
  have hvm_q := vonMangoldt_le_clog2B hqlt
  have hmul : vonMangoldt e.1 * vonMangoldt (if n % 2 = 1 then (n - e.1) / 2 else n - e.1) ≤
      ((e.2.2 : ℝ) * (Real.log 2 / 10)) *
      ((clog2B (if n % 2 = 1 then (n - e.1) / 2 else n - e.1) : ℝ) * Real.log 2) :=
    mul_le_mul hvm_m hvm_q vonMangoldt_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlog2_nn (by norm_num)))
  rw [term2_eq_of_cond hlt hpar htb]
  push_cast
  linarith

private lemma H3_small {n : ℕ} (hlo : 512 ≤ n) (hhi : n < 6000) :
    let P (q : ℕ) := if n % 2 = 1 then n - 2 * q else n - q
    let good (q : ℕ) := q.Prime ∧ 2 * q ≤ n ∧ (P q).Prime ∧ P q ≠ 2
    let W (q : ℕ) := vonMangoldt q * vonMangoldt (P q)
    (∑ q ∈ Finset.range (n / 2 + 1), if good q then (0 : ℝ) else W q) ≤ (n : ℝ) / 4 := by
  intro P good W
  have hcheck : smallLHS n ≤ 52 * n := by
    by_cases h1 : n < 2012
    · exact decide_eq_true_eq.mp (allRange_sound _ 11 512 1500 small_check_0 n hlo h1)
    by_cases h2 : n < 4012
    · exact decide_eq_true_eq.mp (allRange_sound _ 11 2012 2000 small_check_1 n (by omega) h2)
    · exact decide_eq_true_eq.mp (allRange_sound _ 11 4012 1988 small_check_2 n (by omega) hhi)
  apply le_n_div_four_of_nat (lhs := smallLHS n) _ hcheck
  rw [smallLHS_eq, Nat.cast_add, add_mul]
  let S := Finset.range (n / 2 + 1)
  have hW_nn : ∀ q, 0 ≤ W q := fun q => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hsplit : 100 * (∑ q ∈ S, if good q then (0 : ℝ) else W q) ≤
      100 * (∑ q ∈ S.filter (fun q => ¬ q.Prime), W q) +
      100 * (∑ q ∈ S.filter (fun q => q.Prime ∧ ¬ (P q).Prime), W q) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have hqle : q ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    by_cases hg : good q
    · rw [if_pos hg]
      have h1 : 0 ≤ if ¬ q.Prime then W q else 0 := by
        split_ifs
        · exact le_rfl
        · exact hW_nn q
      have h2 : 0 ≤ if q.Prime ∧ ¬ (P q).Prime then W q else 0 := by
        split_ifs
        · exact hW_nn q
        · exact le_rfl
      linarith
    · rw [if_neg hg]
      have h2q : 2 * q ≤ n := by omega
      have hPne2 : P q ≠ 2 := P_ne_two hlo hqle
      by_cases hqp : q.Prime
      · have hnp : ¬ (P q).Prime := fun h => hg ⟨hqp, h2q, h, hPne2⟩
        rw [if_neg (not_not.mpr hqp), if_pos ⟨hqp, hnp⟩, zero_add]
      · rw [if_pos hqp, if_neg (fun h => hqp h.1), add_zero]
  have hs1 : 100 * (∑ q ∈ S.filter (fun q => ¬ q.Prime), W q) ≤
      ((ppList.map (term1 n)).sum : ℝ) * Real.log 2 ^ 2 := by
    let T1 := S.filter (fun q => ¬ q.Prime ∧ IsPrimePow q)
    have hdrop : ∑ q ∈ S.filter (fun q => ¬ q.Prime), W q = ∑ q ∈ T1, W q := by
      symm
      apply Finset.sum_subset
      · intro q hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩
      · intro q hq hqn
        have ⟨hqS, hnp⟩ := Finset.mem_filter.mp hq
        have hnpp : ¬ IsPrimePow q := fun hp => hqn (Finset.mem_filter.mpr ⟨hqS, hnp, hp⟩)
        dsimp only [W]
        rw [vonMangoldt_eq_zero_iff.mpr hnpp, zero_mul]
    rw [hdrop, Finset.mul_sum]
    let filt1 := ppList.filter (fun e => decide (e.1 ≤ n / 2))
    have hsub : T1 ⊆ (filt1.map Prod.fst).toFinset := by
      intro q hq
      have ⟨hqS, hnp, hpp⟩ := Finset.mem_filter.mp hq
      have hqle : q ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqS)
      obtain ⟨p, lp, hmem, _, _, _⟩ := mem_ppList_of_primePow_not_prime hpp hnp (by omega)
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨(q, p, lp), List.mem_filter.mpr ⟨hmem, decide_eq_true hqle⟩, rfl⟩
    have hnd1 : (filt1.map Prod.fst).Nodup :=
      ppList_nodup.sublist (List.filter_sublist.map Prod.fst)
    calc ∑ q ∈ T1, 100 * W q
        ≤ ∑ q ∈ (filt1.map Prod.fst).toFinset, 100 * W q := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro q _ _; exact mul_nonneg (by norm_num) (hW_nn q)
      _ = (filt1.map (fun e => 100 * W e.1)).sum := by
          rw [List.sum_toFinset _ hnd1, List.map_map]; rfl
      _ ≤ (filt1.map (fun e => (term1 n e : ℝ) * Real.log 2 ^ 2)).sum := by
          have hlist : ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, e ∈ ppList ∧ e.1 ≤ n / 2) →
              (l.map (fun e => 100 * W e.1)).sum ≤
              (l.map (fun e => (term1 n e : ℝ) * Real.log 2 ^ 2)).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons e es ih =>
              simp only [List.map_cons, List.sum_cons]
              have ⟨hmem, hle⟩ := hl e (List.mem_cons_self ..)
              have hhead : 100 * W e.1 ≤ (term1 n e : ℝ) * Real.log 2 ^ 2 := by
                unfold term1
                rw [if_pos hle]
                exact pair_weight_le hmem (lt_of_le_of_lt (P_le_n n e.1) hhi)
              exact add_le_add hhead (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
          exact hlist filt1 (fun e he => by
            have ⟨h1, h2⟩ := List.mem_filter.mp he
            exact ⟨h1, decide_eq_true_eq.mp h2⟩)
      _ ≤ (ppList.map (fun e => (term1 n e : ℝ) * Real.log 2 ^ 2)).sum :=
          sum_filter_map_le ppList _ _ (fun _ _ => by positivity)
      _ = ((ppList.map (term1 n)).sum : ℝ) * Real.log 2 ^ 2 := by
          rw [Nat.cast_list_sum, List.sum_map_mul_right, List.map_map]
          rfl
  have hs2 : 100 * (∑ q ∈ S.filter (fun q => q.Prime ∧ ¬ (P q).Prime), W q) ≤
      ((ppList.map (term2 n)).sum : ℝ) * Real.log 2 ^ 2 := by
    let T2 := S.filter (fun q => q.Prime ∧ ¬ (P q).Prime ∧ IsPrimePow (P q))
    have hdrop : ∑ q ∈ S.filter (fun q => q.Prime ∧ ¬ (P q).Prime), W q = ∑ q ∈ T2, W q := by
      symm
      apply Finset.sum_subset
      · intro q hq
        have ⟨h1, h2, h3, _⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
      · intro q hq hqn
        have ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hq
        have hnpp : ¬ IsPrimePow (P q) := fun hp => hqn (Finset.mem_filter.mpr ⟨h1, h2, h3, hp⟩)
        dsimp only [W]
        rw [vonMangoldt_eq_zero_iff.mpr hnpp, mul_zero]
    rw [hdrop, Finset.mul_sum]
    let qOf (m : ℕ) : ℕ := if n % 2 = 1 then (n - m) / 2 else n - m
    let filt := ppList.filter (fun e =>
      decide (e.1 < n) &&
      decide (if n % 2 = 1 then e.1 % 2 = 1 else (n + 1) / 2 ≤ e.1) &&
      primeMask.testBit (qOf e.1))
    have hsub : T2.image P ⊆ (filt.map Prod.fst).toFinset := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have ⟨hqS, hqp, hnp, hpp⟩ := Finset.mem_filter.mp hq
      have hqle : q ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqS)
      have hqpos : 0 < q := hqp.pos
      have hmlt : P q < n := by dsimp only [P]; split_ifs <;> omega
      have hpar : (if n % 2 = 1 then P q % 2 = 1 else (n + 1) / 2 ≤ P q) := by
        dsimp only [P]; split_ifs <;> omega
      have hqeq : qOf (P q) = q := by dsimp only [qOf, P]; split_ifs <;> omega
      have htb : primeMask.testBit (qOf (P q)) = true := by
        rw [hqeq]; exact testBit_primeMask_of_prime hqp (by omega)
      obtain ⟨p, lp, hmem, _, _, _⟩ := mem_ppList_of_primePow_not_prime hpp hnp (by omega)
      rw [List.mem_toFinset]
      refine List.mem_map.mpr ⟨(P q, p, lp), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨hmlt, hpar⟩, htb⟩
    have hqOf_P : ∀ q, q ≤ n / 2 → qOf (P q) = q := by
      intro q hq; dsimp only [qOf, P]; split_ifs <;> omega
    have hsum_img : ∑ q ∈ T2, 100 * W q =
        ∑ m ∈ T2.image P, 100 * (vonMangoldt m * vonMangoldt (qOf m)) := by
      symm
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro q hq
        have hqle : q ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
        rw [hqOf_P q hqle]; dsimp only [W]; ring
      · intro a ha b hb heq
        exact P_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 heq
    rw [hsum_img]
    have hnd_filt : (filt.map Prod.fst).Nodup :=
      ppList_nodup.sublist (List.filter_sublist.map Prod.fst)
    calc ∑ m ∈ T2.image P, 100 * (vonMangoldt m * vonMangoldt (qOf m))
        ≤ ∑ m ∈ (filt.map Prod.fst).toFinset, 100 * (vonMangoldt m * vonMangoldt (qOf m)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro _ _ _; exact mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      _ = (filt.map (fun e => 100 * (vonMangoldt e.1 * vonMangoldt (qOf e.1)))).sum := by
          rw [List.sum_toFinset _ hnd_filt, List.map_map]; rfl
      _ ≤ (filt.map (fun e => (term2 n e : ℝ) * Real.log 2 ^ 2)).sum := by
          have hlist : ∀ l : List (ℕ × ℕ × ℕ),
              (∀ e ∈ l, e ∈ ppList ∧ e.1 < n ∧
                (if n % 2 = 1 then e.1 % 2 = 1 else (n + 1) / 2 ≤ e.1) ∧
                primeMask.testBit (qOf e.1) = true) →
              (l.map (fun e => 100 * (vonMangoldt e.1 * vonMangoldt (qOf e.1)))).sum ≤
              (l.map (fun e => (term2 n e : ℝ) * Real.log 2 ^ 2)).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons e es ih =>
              simp only [List.map_cons, List.sum_cons]
              have ⟨hmem, hlt, hpar, htb⟩ := hl e (List.mem_cons_self ..)
              have hhead : 100 * (vonMangoldt e.1 * vonMangoldt (qOf e.1)) ≤
                  (term2 n e : ℝ) * Real.log 2 ^ 2 :=
                hs2_term_le hhi hmem hlt hpar htb
              exact add_le_add hhead (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
          exact hlist filt (by
            intro e he
            have ⟨h1, h2⟩ := List.mem_filter.mp he
            rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
            exact ⟨h1, h2.1.1, h2.1.2, h2.2⟩)
      _ ≤ (ppList.map (fun e => (term2 n e : ℝ) * Real.log 2 ^ 2)).sum :=
          sum_filter_map_le ppList
            (fun e =>
              decide (e.1 < n) &&
              decide (if n % 2 = 1 then e.1 % 2 = 1 else (n + 1) / 2 ≤ e.1) &&
              primeMask.testBit (qOf e.1))
            (fun e => (term2 n e : ℝ) * Real.log 2 ^ 2)
            (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ = ((ppList.map (term2 n)).sum : ℝ) * Real.log 2 ^ 2 := by
          rw [Nat.cast_list_sum, List.sum_map_mul_right, List.map_map]
          rfl
  linarith

end OMA.R_OeisA191004_conjecture_1_R2_H1_R1.H3Proof

theorem OMA.solution : OMA.R_OeisA191004_conjecture_1_R2_H1_R1.H3 := by
  intro n hn
  by_cases h1 : n < 6000
  · exact OMA.R_OeisA191004_conjecture_1_R2_H1_R1.H3Proof.H3_small hn h1
  by_cases h2 : n < 2 ^ 19
  · exact OMA.R_OeisA191004_conjecture_1_R2_H1_R1.H3Proof.H3_mid (by omega) h2
  · exact OMA.R_OeisA191004_conjecture_1_R2_H1_R1.H3Proof.H3_large (by omega)
