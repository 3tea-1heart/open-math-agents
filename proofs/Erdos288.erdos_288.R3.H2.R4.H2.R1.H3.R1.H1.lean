import OMAReductions.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H1.R1
-- Credit: @justinehler

/-
# Reduction `Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H1.R1`

Substantive Sylvester-Schur LCM reduction for `50 ≤ b ≤ 300` in Erdős 288 (R4 branch):

1. **Prime-power LCM bound**: proves `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`
   and (for `c = d`) `c ∣ Nat.lcmUpto b`.
2. **Chebyshev cap on `[50, 300]`**: proves `Nat.lcmUpto b ≤ 3 ^ b` for all `50 ≤ b ≤ 300`
   via 18 prime-power factorization checkpoints covering `[49, 300]`.
3. **Uniqueness discharged**: proves `5 * (d - c) < 3 * b` unconditionally (via
   `5 ^ L * L! ≤ 2 ^ L * L ^ L` for `L ≥ 32`), automatically discharging
   `(∀ z ∈ Finset.Icc c d, p ∣ z → z = y)` for every prime `p ∈ (3b/5, b]`.
4. **Quadratic lower bound on `d`**: using the 4-prime cover `{47, 79, 131, 211}` of
   `(3b/5, b]` on `[50, 300]`, proves `3 * b * (3 * b - 5) ≤ 25 * d`.
5. **Sharp interval length tightening**: reduces `d - c + 1 < b` by >5x to
   `5 * (d - c + 1) ≤ b`.
6. **Structural split**: isolates the singleton divisor case `c = d` (`H1`) from the
   multi-element case `c < d` (`H2`), both carrying unconditional `p ^ 2 ∣ p + y` coverage.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H1_R1

open scoped BigOperators Nat

-- ============================================================================
-- Section 1: Sylvester-Schur prime-power LCM bound
-- ============================================================================

private lemma prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, k = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, mul_comm]

private lemma padicValNat_prod_eq_sum {ι : Type*} {q : ℕ} (hq : q.Prime) (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat q (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat q (f x) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (by simp)
    have hfs : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (by simp [hx])
    have hprod_ne : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul hfa hprod_ne, ih hfs]

private lemma padicValNat_le_of_dvd_sub {q a b : ℕ} (hq : q.Prime)
    (hle : padicValNat q a ≤ padicValNat q b) (hne : a ≠ b) :
    padicValNat q a ≤ padicValNat q (max a b - min a b) := by
  have hda : q ^ padicValNat q a ∣ a := pow_padicValNat_dvd
  have hdb : q ^ padicValNat q a ∣ b := (pow_dvd_pow q hle).trans pow_padicValNat_dvd
  have hdiff : q ^ padicValNat q a ∣ max a b - min a b := by
    rcases le_or_gt a b with h | h
    · rw [max_eq_right h, min_eq_left h]
      exact Nat.dvd_sub hdb hda
    · rw [max_eq_left h.le, min_eq_right h.le]
      exact Nat.dvd_sub hda hdb
  have hpos : max a b - min a b ≠ 0 := by omega
  have : Fact q.Prime := ⟨hq⟩
  exact (padicValNat_dvd_iff_le hpos).mp hdiff

private lemma sum_padicValNat_erase_le_factorial {q c d z0 : ℕ} (hq : q.Prime)
    (hc : 1 ≤ c) (hz0 : z0 ∈ Finset.Icc c d)
    (hmax : ∀ z ∈ Finset.Icc c d, padicValNat q z ≤ padicValNat q z0) :
    ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q z ≤ padicValNat q (d - c).factorial := by
  have hz0_mem := Finset.mem_Icc.mp hz0
  have : Fact q.Prime := ⟨hq⟩
  have h1 : ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q z ≤
      ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q (max z z0 - min z z0) := by
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨hne, hzin⟩ := Finset.mem_erase.mp hz
    exact padicValNat_le_of_dvd_sub hq (hmax z hzin) hne
  let L := Finset.Ico c z0
  let R := Finset.Ioc z0 d
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [L, R, Finset.mem_Ico, Finset.mem_Ioc] at hxL hxR
    omega
  have hunion : (Finset.Icc c d).erase z0 = L ∪ R := by
    ext x
    simp only [L, R, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hL_sum : ∑ z ∈ L, padicValNat q (max z z0 - min z z0) =
      padicValNat q (z0 - c).factorial := by
    have hbij : ∑ z ∈ L, padicValNat q (max z z0 - min z z0) =
        ∑ k ∈ Finset.Icc 1 (z0 - c), padicValNat q k := by
      refine Finset.sum_bij (fun z _ => z0 - z) ?_ ?_ ?_ ?_
      · intro z hz; simp only [L, Finset.mem_Ico] at hz; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb hab; simp only [L, Finset.mem_Ico] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨z0 - k, by simp only [L, Finset.mem_Ico]; omega, by omega⟩
      · intro z hz; simp only [L, Finset.mem_Ico] at hz
        congr 1; omega
    rw [hbij]
    have hprod_ne : ∀ k ∈ Finset.Icc 1 (z0 - c), k ≠ 0 := by
      intro k hk; simp only [Finset.mem_Icc] at hk; omega
    rw [← padicValNat_prod_eq_sum hq _ _ hprod_ne]
    congr 1
    exact prod_Icc_one_eq_factorial (z0 - c)
  have hR_sum : ∑ z ∈ R, padicValNat q (max z z0 - min z z0) =
      padicValNat q (d - z0).factorial := by
    have hbij : ∑ z ∈ R, padicValNat q (max z z0 - min z z0) =
        ∑ k ∈ Finset.Icc 1 (d - z0), padicValNat q k := by
      refine Finset.sum_bij (fun z _ => z - z0) ?_ ?_ ?_ ?_
      · intro z hz; simp only [R, Finset.mem_Ioc] at hz; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb hab; simp only [R, Finset.mem_Ioc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨z0 + k, by simp only [R, Finset.mem_Ioc]; omega, by omega⟩
      · intro z hz; simp only [R, Finset.mem_Ioc] at hz
        congr 1; omega
    rw [hbij]
    have hprod_ne : ∀ k ∈ Finset.Icc 1 (d - z0), k ≠ 0 := by
      intro k hk; simp only [Finset.mem_Icc] at hk; omega
    rw [← padicValNat_prod_eq_sum hq _ _ hprod_ne]
    congr 1
    exact prod_Icc_one_eq_factorial (d - z0)
  have hfac_dvd : (z0 - c).factorial * (d - z0).factorial ∣ (d - c).factorial := by
    have hle : z0 - c ≤ d - c := by omega
    have hsub : d - c - (z0 - c) = d - z0 := by omega
    have h := Nat.factorial_mul_factorial_dvd_factorial hle
    rwa [hsub] at h
  calc ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q z
      ≤ ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q (max z z0 - min z z0) := h1
    _ = (∑ z ∈ L, padicValNat q (max z z0 - min z z0)) +
          (∑ z ∈ R, padicValNat q (max z z0 - min z z0)) := by
        rw [hunion, Finset.sum_union hdisj]
    _ = padicValNat q (z0 - c).factorial + padicValNat q (d - z0).factorial := by
        rw [hL_sum, hR_sum]
    _ = padicValNat q ((z0 - c).factorial * (d - z0).factorial) := by
        rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    _ ≤ padicValNat q (d - c).factorial := by
        exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
          (pow_padicValNat_dvd.trans hfac_dvd)

private lemma prod_Icc_dvd_factorial_mul_lcmUpto {b c d : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    (∏ z ∈ Finset.Icc c d, z) ∣ (d - c).factorial * Nat.lcmUpto b := by
  have hprod_ne : (∏ z ∈ Finset.Icc c d, z) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun z hz => ?_
    have := Finset.mem_Icc.mp hz; omega
  have hrhs_ne : (d - c).factorial * Nat.lcmUpto b ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.lcmUpto_ne_zero b)
  rw [← Nat.factorization_le_iff_dvd hprod_ne hrhs_ne]
  intro q
  by_cases hq : q.Prime
  · have : Fact q.Prime := ⟨hq⟩
    have hne : (Finset.Icc c d).Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩
    obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image (Finset.Icc c d) (fun z => padicValNat q z) hne
    have hz0_pow : q ^ padicValNat q z0 ≤ b := hsmooth z0 hz0 q hq
    have hlog : padicValNat q z0 ≤ q.log b := Nat.le_log_of_pow_le hq.one_lt hz0_pow
    have hrest := sum_padicValNat_erase_le_factorial hq hc hz0 hmax
    have hsum_eq : (∏ z ∈ Finset.Icc c d, z).factorization q =
        ∑ z ∈ Finset.Icc c d, padicValNat q z := by
      rw [Nat.factorization_def _ hq]
      exact padicValNat_prod_eq_sum hq _ _ (fun z hz => by have := Finset.mem_Icc.mp hz; omega)
    rw [hsum_eq, ← Finset.add_sum_erase _ _ hz0]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.lcmUpto_ne_zero b),
      Finsupp.add_apply, Nat.factorization_lcmUpto b hq,
      Nat.factorization_def _ hq]
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq,
      Nat.factorization_eq_zero_of_not_prime _ hq]

private lemma choose_mul_len_le_lcmUpto {b c d : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    (d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b := by
  have hdvd := prod_Icc_dvd_factorial_mul_lcmUpto hc hcd hsmooth
  let L := d - c + 1
  have hprod_eq : (∏ z ∈ Finset.Icc c d, z) = d.descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range d L]
    refine Finset.prod_bij (fun z _ => d - z) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_Icc] at hz; simp only [Finset.mem_range]; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨d - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro z hz; simp only [Finset.mem_Icc] at hz; omega
  have hdesc_eq : d.descFactorial L = L.factorial * Nat.choose d L :=
    Nat.descFactorial_eq_factorial_mul_choose d L
  have hfac_eq : L.factorial = L * (d - c).factorial := Nat.factorial_succ (d - c)
  rw [hprod_eq, hdesc_eq, hfac_eq] at hdvd
  have hmul : (d - c).factorial * (L * Nat.choose d L) ∣ (d - c).factorial * Nat.lcmUpto b := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdvd
  have hdiv : L * Nat.choose d L ∣ Nat.lcmUpto b :=
    (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos (d - c))).mp hmul
  exact Nat.le_of_dvd (Nat.lcmUpto_pos b) hdiv

private lemma single_dvd_lcmUpto {b y : ℕ} (hy : 1 ≤ y)
    (hsmooth : ∀ p : ℕ, p.Prime → p ^ padicValNat p y ≤ b) :
    y ∣ Nat.lcmUpto b := by
  have hdvd := prod_Icc_dvd_factorial_mul_lcmUpto (b := b) hy le_rfl (fun z hz p hp => by
    simp only [Finset.mem_Icc] at hz
    have hzy : z = y := by omega
    rw [hzy]
    exact hsmooth p hp)
  simpa using hdvd

-- ============================================================================
-- Section 2: Elementary factorial lower bound and choose monotonicity
-- ============================================================================

private lemma two_mul_pow_le_succ_pow {k : ℕ} (hk : 1 ≤ k) :
    2 * k ^ k ≤ (k + 1) ^ k := by
  have h : (k + 1) ^ k = ∑ m ∈ Finset.range (k + 1), k ^ m * 1 ^ (k - m) * Nat.choose k m := by
    simpa using add_pow k 1 k
  have hsub : ({k, k - 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]; omega
  have hne : k ≠ k - 1 := by omega
  have hsum_le : ∑ m ∈ ({k, k - 1} : Finset ℕ), k ^ m * 1 ^ (k - m) * Nat.choose k m ≤
      ∑ m ∈ Finset.range (k + 1), k ^ m * 1 ^ (k - m) * Nat.choose k m :=
    Finset.sum_le_sum_of_subset hsub
  rw [← h, Finset.sum_pair hne] at hsum_le
  have hterm1 : k ^ k * 1 ^ (k - k) * Nat.choose k k = k ^ k := by simp
  have hterm2 : k ^ (k - 1) * 1 ^ (k - (k - 1)) * Nat.choose k (k - 1) = k ^ k := by
    have h1 : k - (k - 1) = 1 := by omega
    rw [h1, one_pow, mul_one, Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1),
      Nat.choose_one_right]
    rw [show k ^ k = k ^ ((k - 1) + 1) by congr 1; omega, pow_succ]
  linarith

private lemma two_pow_mul_factorial_le_pow {L : ℕ} (hL : 6 ≤ L) :
    2 ^ L * L.factorial ≤ L ^ L := by
  induction L with
  | zero => omega
  | succ k ih =>
    by_cases h6 : k = 5
    · subst h6; norm_num
    · have ih' := ih (by omega)
      have hbern := two_mul_pow_le_succ_pow (k := k) (by omega)
      rw [pow_succ 2 k, Nat.factorial_succ, pow_succ (k + 1) k]
      calc 2 ^ k * 2 * ((k + 1) * k.factorial)
          = (k + 1) * (2 * (2 ^ k * k.factorial)) := by ring
        _ ≤ (k + 1) * (2 * k ^ k) := by gcongr
        _ ≤ (k + 1) * (k + 1) ^ k := by gcongr
        _ = (k + 1) ^ k * (k + 1) := by ring

private lemma two_mul_sub_pow_le_choose {d L : ℕ} (hL : 6 ≤ L) (hLd : L ≤ d) :
    (2 * (d - L)) ^ L ≤ L ^ L * Nat.choose d L := by
  have hdesc : (d - L) ^ L ≤ d.descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    have h1 : (d - L) ^ L = ∏ _i ∈ Finset.range L, (d - L) := by simp
    rw [h1]
    exact Finset.prod_le_prod' fun i hi => by simp only [Finset.mem_range] at hi; omega
  have hfac := two_pow_mul_factorial_le_pow hL
  calc (2 * (d - L)) ^ L = 2 ^ L * (d - L) ^ L := mul_pow 2 (d - L) L
    _ ≤ 2 ^ L * d.descFactorial L := Nat.mul_le_mul_left _ hdesc
    _ = (2 ^ L * L.factorial) * Nat.choose d L := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ L ^ L * Nat.choose d L := Nat.mul_le_mul_right _ hfac

private lemma choose_le_choose_of_two_mul_le {d k m : ℕ} (hkm : k ≤ m) (h2m : 2 * m ≤ d) :
    Nat.choose d k ≤ Nat.choose d m := by
  induction m with
  | zero => simp [Nat.eq_zero_of_le_zero hkm]
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; exact le_rfl
    · have ih' := ih (by omega) (by omega)
      have hstep : Nat.choose d m ≤ Nat.choose d (m + 1) := by
        have heq := Nat.choose_succ_right_eq d m
        have hle : m + 1 ≤ d - m := by omega
        have h1 : (m + 1) * Nat.choose d m ≤ (d - m) * Nat.choose d m :=
          Nat.mul_le_mul_right _ hle
        rw [mul_comm (d - m), ← heq] at h1
        exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using h1) (Nat.succ_pos m)
      exact ih'.trans hstep

-- ============================================================================
-- Section 3: Exact Chebyshev cap Nat.lcmUpto b ≤ 3 ^ b on [50, 300]
-- ============================================================================

private def primesList300 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private lemma mem_primesList300_block {lo len : ℕ}
    (hcheck : (List.range len).all (fun i =>
      let k := lo + i
      decide (k < 2) || primesList300.contains k ||
      (List.range 18).any (fun d => decide (2 ≤ d ∧ d * d ≤ k ∧ k % d = 0))) = true)
    {p : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hhi : p < lo + len) :
    p ∈ primesList300 := by
  have hmem : p - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp hcheck (p - lo) hmem
  have hpeq : lo + (p - lo) = p := by omega
  simp only [hpeq, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.any_eq_true] at hrow
  rcases hrow with (hlt | hpin) | ⟨d, _, hd2, hdsq, hdmod⟩
  · exact absurd hp.two_le (by omega)
  · exact hpin
  · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hdmod
    have hlt_p : d < p := by nlinarith
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hEq <;> omega

private lemma mem_primesList300_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 300) :
    p ∈ primesList300 := by
  by_cases h0 : p < 32
  · exact mem_primesList300_block (lo := 0) (len := 32) (by decide) hp (by omega) h0
  by_cases h1 : p < 64
  · exact mem_primesList300_block (lo := 32) (len := 32) (by decide) hp (by omega) h1
  by_cases h2 : p < 96
  · exact mem_primesList300_block (lo := 64) (len := 32) (by decide) hp (by omega) h2
  by_cases h3 : p < 128
  · exact mem_primesList300_block (lo := 96) (len := 32) (by decide) hp (by omega) h3
  by_cases h4 : p < 160
  · exact mem_primesList300_block (lo := 128) (len := 32) (by decide) hp (by omega) h4
  by_cases h5 : p < 192
  · exact mem_primesList300_block (lo := 160) (len := 32) (by decide) hp (by omega) h5
  by_cases h6 : p < 224
  · exact mem_primesList300_block (lo := 192) (len := 32) (by decide) hp (by omega) h6
  by_cases h7 : p < 256
  · exact mem_primesList300_block (lo := 224) (len := 32) (by decide) hp (by omega) h7
  by_cases h8 : p < 288
  · exact mem_primesList300_block (lo := 256) (len := 32) (by decide) hp (by omega) h8
  · exact mem_primesList300_block (lo := 288) (len := 13) (by decide) hp (by omega) (by omega)

private lemma lcmUpto_le_prod_cap (hi : ℕ) (hhi : hi ≤ 300) (caps : List (ℕ × ℕ))
    (hnodup : (caps.map Prod.fst).Nodup)
    (hcover : primesList300.all (fun p => decide (hi < p) || caps.any (fun pe => pe.1 == p)) = true)
    (hexp : caps.all (fun pe => 2 ≤ pe.1 && decide (hi < pe.1 ^ (pe.2 + 1))) = true) :
    Nat.lcmUpto hi ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod := by
  have hcov : ∀ p ∈ primesList300, p ≤ hi → ∃ e, (p, e) ∈ caps := by
    intro p hp hple
    have hrow := List.all_eq_true.mp hcover p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hrow
    rcases hrow with hgt | ⟨pe, hpe, hpe1⟩
    · omega
    · exact ⟨pe.2, by rw [← hpe1]; exact hpe⟩
  rw [Nat.lcmUpto_eq_prod_pow_log]
  let capFn : ℕ → ℕ := fun p => match caps.find? (fun pe => pe.1 == p) with
    | some pe => pe.2
    | none => 0
  have hcap_mem : ∀ pe ∈ caps, capFn pe.1 = pe.2 := by
    intro pe hpe
    have hex : ∃ q, caps.find? (fun x => x.1 == pe.1) = some q := by
      cases h : caps.find? (fun x => x.1 == pe.1) with
      | none => have := List.find?_eq_none.mp h pe hpe; simp at this
      | some q => exact ⟨q, rfl⟩
    obtain ⟨q, hq⟩ := hex
    have hq_mem : q ∈ caps := List.mem_of_find?_eq_some hq
    have hq_fst : q.1 = pe.1 := by
      have := List.find?_some hq
      simpa using this
    have hq_eq : q = pe := by
      have hnd := List.nodup_iff_injective_getElem.mp hnodup
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hq_mem
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hpe
      have hij : i = j := by
        have hEq := hnd (a₁ := ⟨i, by simp [hi_lt]⟩) (a₂ := ⟨j, by simp [hj_lt]⟩) (by
          simp [hi_eq, hj_eq, hq_fst])
        simpa using congrArg Fin.val hEq
      subst hij
      rw [← hi_eq, hj_eq]
    dsimp only [capFn]
    rw [hq, hq_eq]
  let S : Finset ℕ := (caps.map Prod.fst).toFinset
  have hsub : Nat.primesLE hi ⊆ S := by
    intro p hp
    have hp_mem := Nat.mem_primesLE.mp hp
    obtain ⟨e, he⟩ := hcov p (mem_primesList300_of_prime hp_mem.2 (hp_mem.1.trans hhi)) hp_mem.1
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨(p, e), he, rfl⟩
  have hprod_eq : ∏ p ∈ S, p ^ capFn p = (caps.map (fun pe => pe.1 ^ pe.2)).prod := by
    rw [List.prod_toFinset _ hnodup, List.map_map]
    congr 1
    refine List.map_congr_left fun pe hpe => ?_
    simp only [Function.comp_apply, hcap_mem pe hpe]
  rw [← hprod_eq]
  calc ∏ p ∈ Nat.primesLE hi, p ^ p.log hi
      ≤ ∏ p ∈ Nat.primesLE hi, p ^ capFn p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hp_mem := Nat.mem_primesLE.mp hp
        obtain ⟨e, he⟩ := hcov p (mem_primesList300_of_prime hp_mem.2 (hp_mem.1.trans hhi)) hp_mem.1
        have hce : capFn p = e := hcap_mem (p, e) he
        rw [hce]
        have hrow := List.all_eq_true.mp hexp (p, e) he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        have hle_exp : p.log hi ≤ e := by
          by_cases hhi0 : hi = 0
          · subst hhi0; simp
          · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hhi0 hrow.2)
        exact Nat.pow_le_pow_right hp_mem.2.pos hle_exp
    _ ≤ ∏ p ∈ S, p ^ capFn p := by
        refine Finset.prod_le_prod_of_subset_of_one_le' hsub ?_
        intro p hp _
        rw [List.mem_toFinset, List.mem_map] at hp
        obtain ⟨pe, hpe, rfl⟩ := hp
        have hrow := List.all_eq_true.mp hexp pe hpe
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        exact Nat.one_le_pow _ _ (by omega)

private lemma lcmUpto_58_le : Nat.lcmUpto 58 ≤ 3 ^ 49 := by
  let caps : List (ℕ × ℕ) := [(2, 5), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1)]
  have h1 : Nat.lcmUpto 58 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 58 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 49 := by decide
  exact h1.trans h2

private lemma lcmUpto_66_le : Nat.lcmUpto 66 ≤ 3 ^ 58 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1)]
  have h1 : Nat.lcmUpto 66 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 66 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 58 := by decide
  exact h1.trans h2

private lemma lcmUpto_72_le : Nat.lcmUpto 72 ≤ 3 ^ 66 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1)]
  have h1 : Nat.lcmUpto 72 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 72 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 66 := by decide
  exact h1.trans h2

private lemma lcmUpto_78_le : Nat.lcmUpto 78 ≤ 3 ^ 72 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)]
  have h1 : Nat.lcmUpto 78 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 78 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 72 := by decide
  exact h1.trans h2

private lemma lcmUpto_88_le : Nat.lcmUpto 88 ≤ 3 ^ 78 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1)]
  have h1 : Nat.lcmUpto 88 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 88 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 78 := by decide
  exact h1.trans h2

private lemma lcmUpto_100_le : Nat.lcmUpto 100 ≤ 3 ^ 88 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1)]
  have h1 : Nat.lcmUpto 100 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 100 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 88 := by decide
  exact h1.trans h2

private lemma lcmUpto_108_le : Nat.lcmUpto 108 ≤ 3 ^ 100 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1)]
  have h1 : Nat.lcmUpto 108 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 108 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 100 := by decide
  exact h1.trans h2

private lemma lcmUpto_120_le : Nat.lcmUpto 120 ≤ 3 ^ 108 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1)]
  have h1 : Nat.lcmUpto 120 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 120 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 108 := by decide
  exact h1.trans h2

private lemma lcmUpto_136_le : Nat.lcmUpto 136 ≤ 3 ^ 120 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1)]
  have h1 : Nat.lcmUpto 136 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 136 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 120 := by decide
  exact h1.trans h2

private lemma lcmUpto_150_le : Nat.lcmUpto 150 ≤ 3 ^ 136 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1)]
  have h1 : Nat.lcmUpto 150 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 150 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 136 := by decide
  exact h1.trans h2

private lemma lcmUpto_166_le : Nat.lcmUpto 166 ≤ 3 ^ 150 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1)]
  have h1 : Nat.lcmUpto 166 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 166 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 150 := by decide
  exact h1.trans h2

private lemma lcmUpto_180_le : Nat.lcmUpto 180 ≤ 3 ^ 166 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1)]
  have h1 : Nat.lcmUpto 180 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 180 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 166 := by decide
  exact h1.trans h2

private lemma lcmUpto_196_le : Nat.lcmUpto 196 ≤ 3 ^ 180 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1)]
  have h1 : Nat.lcmUpto 196 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 196 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 180 := by decide
  exact h1.trans h2

private lemma lcmUpto_222_le : Nat.lcmUpto 222 ≤ 3 ^ 196 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1)]
  have h1 : Nat.lcmUpto 222 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 222 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 196 := by decide
  exact h1.trans h2

private lemma lcmUpto_240_le : Nat.lcmUpto 240 ≤ 3 ^ 222 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1)]
  have h1 : Nat.lcmUpto 240 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 240 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 222 := by decide
  exact h1.trans h2

private lemma lcmUpto_268_le : Nat.lcmUpto 268 ≤ 3 ^ 240 := by
  let caps : List (ℕ × ℕ) := [(2, 8), (3, 5), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1)]
  have h1 : Nat.lcmUpto 268 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 268 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 240 := by decide
  exact h1.trans h2

private lemma lcmUpto_292_le : Nat.lcmUpto 292 ≤ 3 ^ 134 * 3 ^ 134 := by
  let caps : List (ℕ × ℕ) := [(2, 8), (3, 5), (5, 3), (7, 2), (11, 2), (13, 2), (17, 2), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1), (283, 1)]
  have h1 : Nat.lcmUpto 292 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 292 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 134 * 3 ^ 134 := by decide
  exact h1.trans h2

private lemma lcmUpto_300_le : Nat.lcmUpto 300 ≤ 3 ^ 146 * 3 ^ 146 := by
  let caps : List (ℕ × ℕ) := [(2, 8), (3, 5), (5, 3), (7, 2), (11, 2), (13, 2), (17, 2), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1), (283, 1), (293, 1)]
  have h1 : Nat.lcmUpto 300 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 300 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 146 * 3 ^ 146 := by decide
  exact h1.trans h2

private lemma lcmUpto_le_three_pow {b : ℕ} (hb50 : 50 ≤ b) (hb300 : b ≤ 300) :
    Nat.lcmUpto b ≤ 3 ^ b := by
  by_cases h0 : b ≤ 58
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 58 := Nat.le_of_dvd (Nat.lcmUpto_pos 58)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h0))
    have hpow : 3 ^ 49 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_58_le.trans hpow)
  by_cases h1 : b ≤ 66
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 66 := Nat.le_of_dvd (Nat.lcmUpto_pos 66)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h1))
    have hpow : 3 ^ 58 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_66_le.trans hpow)
  by_cases h2 : b ≤ 72
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 72 := Nat.le_of_dvd (Nat.lcmUpto_pos 72)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h2))
    have hpow : 3 ^ 66 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_72_le.trans hpow)
  by_cases h3 : b ≤ 78
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 78 := Nat.le_of_dvd (Nat.lcmUpto_pos 78)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h3))
    have hpow : 3 ^ 72 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_78_le.trans hpow)
  by_cases h4 : b ≤ 88
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 88 := Nat.le_of_dvd (Nat.lcmUpto_pos 88)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h4))
    have hpow : 3 ^ 78 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_88_le.trans hpow)
  by_cases h5 : b ≤ 100
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 100 := Nat.le_of_dvd (Nat.lcmUpto_pos 100)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h5))
    have hpow : 3 ^ 88 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_100_le.trans hpow)
  by_cases h6 : b ≤ 108
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 108 := Nat.le_of_dvd (Nat.lcmUpto_pos 108)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h6))
    have hpow : 3 ^ 100 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_108_le.trans hpow)
  by_cases h7 : b ≤ 120
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 120 := Nat.le_of_dvd (Nat.lcmUpto_pos 120)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h7))
    have hpow : 3 ^ 108 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_120_le.trans hpow)
  by_cases h8 : b ≤ 136
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 136 := Nat.le_of_dvd (Nat.lcmUpto_pos 136)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h8))
    have hpow : 3 ^ 120 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_136_le.trans hpow)
  by_cases h9 : b ≤ 150
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 150 := Nat.le_of_dvd (Nat.lcmUpto_pos 150)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h9))
    have hpow : 3 ^ 136 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_150_le.trans hpow)
  by_cases h10 : b ≤ 166
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 166 := Nat.le_of_dvd (Nat.lcmUpto_pos 166)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h10))
    have hpow : 3 ^ 150 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_166_le.trans hpow)
  by_cases h11 : b ≤ 180
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 180 := Nat.le_of_dvd (Nat.lcmUpto_pos 180)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h11))
    have hpow : 3 ^ 166 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_180_le.trans hpow)
  by_cases h12 : b ≤ 196
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 196 := Nat.le_of_dvd (Nat.lcmUpto_pos 196)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h12))
    have hpow : 3 ^ 180 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_196_le.trans hpow)
  by_cases h13 : b ≤ 222
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 222 := Nat.le_of_dvd (Nat.lcmUpto_pos 222)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h13))
    have hpow : 3 ^ 196 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_222_le.trans hpow)
  by_cases h14 : b ≤ 240
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 240 := Nat.le_of_dvd (Nat.lcmUpto_pos 240)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h14))
    have hpow : 3 ^ 222 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_240_le.trans hpow)
  by_cases h15 : b ≤ 268
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 268 := Nat.le_of_dvd (Nat.lcmUpto_pos 268)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h15))
    have hpow : 3 ^ 240 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_268_le.trans hpow)
  by_cases h16 : b ≤ 292
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 292 := Nat.le_of_dvd (Nat.lcmUpto_pos 292)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h16))
    have hpow : 3 ^ 134 * 3 ^ 134 ≤ 3 ^ b := by
      have h1 : 134 ≤ b / 2 := by omega
      have h2 : 134 ≤ b - b / 2 := by omega
      calc 3 ^ 134 * 3 ^ 134 ≤ 3 ^ (b / 2) * 3 ^ (b - b / 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_le_pow_right (by norm_num) h2)
        _ = 3 ^ b := by rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self b 2)]
    exact hm.trans (lcmUpto_292_le.trans hpow)
  by_cases h17 : b ≤ 300
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 300 := Nat.le_of_dvd (Nat.lcmUpto_pos 300)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h17))
    have hpow : 3 ^ 146 * 3 ^ 146 ≤ 3 ^ b := by
      have h1 : 146 ≤ b / 2 := by omega
      have h2 : 146 ≤ b - b / 2 := by omega
      calc 3 ^ 146 * 3 ^ 146 ≤ 3 ^ (b / 2) * 3 ^ (b - b / 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_le_pow_right (by norm_num) h2)
        _ = 3 ^ b := by rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self b 2)]
    exact hm.trans (lcmUpto_300_le.trans hpow)
  · omega

-- ============================================================================
-- Section 4: Uniqueness discharge, prime cover, and length tightening
-- ============================================================================

private lemma five_mul_pow_le_two_succ_pow {k : ℕ} (hk : 6 ≤ k) :
    5 * k ^ k ≤ 2 * (k + 1) ^ k := by
  have h : (k + 1) ^ k = ∑ m ∈ Finset.range (k + 1), k ^ m * 1 ^ (k - m) * Nat.choose k m := by
    simpa using add_pow k 1 k
  have hsub : ({k, k - 1, k - 2, k - 3} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]; omega
  have hsum_le : ∑ m ∈ ({k, k - 1, k - 2, k - 3} : Finset ℕ), k ^ m * 1 ^ (k - m) * Nat.choose k m ≤
      ∑ m ∈ Finset.range (k + 1), k ^ m * 1 ^ (k - m) * Nat.choose k m :=
    Finset.sum_le_sum_of_subset hsub
  rw [← h, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_pair (by omega)] at hsum_le
  have ht0 : k ^ k * 1 ^ (k - k) * Nat.choose k k = k ^ k := by simp
  have ht1 : k ^ (k - 1) * 1 ^ (k - (k - 1)) * Nat.choose k (k - 1) = k ^ k := by
    rw [show k - (k - 1) = 1 by omega, one_pow, mul_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right]
    rw [show k ^ k = k ^ ((k - 1) + 1) by congr 1; omega, pow_succ]
  have ht2 : 2 * (k ^ (k - 2) * 1 ^ (k - (k - 2)) * Nat.choose k (k - 2)) = (k - 1) * k ^ (k - 1) := by
    rw [show k - (k - 2) = 2 by omega, one_pow, mul_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 2) + 2)]
    have hc2 : 2 * Nat.choose k 2 = k * (k - 1) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose k 2
      simpa [Nat.descFactorial_succ, Nat.factorial, mul_comm] using hdesc.symm
    have hkp : k ^ (k - 2) * k = k ^ (k - 1) := by
      rw [show k ^ (k - 1) = k ^ ((k - 2) + 1) by congr 1; omega, pow_succ]
    calc 2 * (k ^ (k - 2) * Nat.choose k 2)
        = k ^ (k - 2) * (2 * Nat.choose k 2) := by ring
      _ = k ^ (k - 2) * (k * (k - 1)) := by rw [hc2]
      _ = (k - 1) * (k ^ (k - 2) * k) := by ring
      _ = (k - 1) * k ^ (k - 1) := by rw [hkp]
  have ht3 : 6 * (k ^ (k - 3) * 1 ^ (k - (k - 3)) * Nat.choose k (k - 3)) =
      (k - 1) * (k - 2) * k ^ (k - 2) := by
    rw [show k - (k - 3) = 3 by omega, one_pow, mul_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 3) + 3)]
    have hc3 : 6 * Nat.choose k 3 = k * (k - 1) * (k - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose k 3
      simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc, mul_left_comm, mul_comm] using hdesc.symm
    have hkp : k ^ (k - 3) * k = k ^ (k - 2) := by
      rw [show k ^ (k - 2) = k ^ ((k - 3) + 1) by congr 1; omega, pow_succ]
    calc 6 * (k ^ (k - 3) * Nat.choose k 3)
        = k ^ (k - 3) * (6 * Nat.choose k 3) := by ring
      _ = k ^ (k - 3) * (k * (k - 1) * (k - 2)) := by rw [hc3]
      _ = (k - 1) * (k - 2) * (k ^ (k - 3) * k) := by ring
      _ = (k - 1) * (k - 2) * k ^ (k - 2) := by rw [hkp]
  have hpow1 : k * k ^ (k - 1) = k ^ k := by
    rw [show k ^ k = k ^ ((k - 1) + 1) by congr 1; omega, pow_succ']
  have hpow2 : k * (k * k ^ (k - 2)) = k ^ k := by
    rw [← mul_assoc]
    have h1 : k * k ^ (k - 2) = k ^ (k - 1) := by
      rw [show k ^ (k - 1) = k ^ ((k - 2) + 1) by congr 1; omega, pow_succ']
    calc k * k * k ^ (k - 2) = k * (k * k ^ (k - 2)) := by ring
      _ = k * k ^ (k - 1) := by rw [h1]
      _ = k ^ k := hpow1
  have hmul6 : 15 * k ^ k ≤ 6 * (k + 1) ^ k := by
    have h6 : 6 * (k ^ k + (k ^ k + k ^ (k - 2) * 1 ^ (k - (k - 2)) * Nat.choose k (k - 2) +
        k ^ (k - 3) * 1 ^ (k - (k - 3)) * Nat.choose k (k - 3))) ≤ 6 * (k + 1) ^ k := by
      linarith
    have hpoly : 3 * k ^ k ≤ 3 * (k - 1) * k ^ (k - 1) + (k - 1) * (k - 2) * k ^ (k - 2) := by
      have hcoef : 3 * k * k ≤ 3 * (k - 1) * k + (k - 1) * (k - 2) := by
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega]; nlinarith
      calc 3 * k ^ k = 3 * k * k * k ^ (k - 2) := by rw [← hpow2]; ring
        _ ≤ (3 * (k - 1) * k + (k - 1) * (k - 2)) * k ^ (k - 2) := Nat.mul_le_mul_right _ hcoef
        _ = 3 * (k - 1) * (k * k ^ (k - 2)) + (k - 1) * (k - 2) * k ^ (k - 2) := by ring
        _ = 3 * (k - 1) * k ^ (k - 1) + (k - 1) * (k - 2) * k ^ (k - 2) := by
            have h1 : k * k ^ (k - 2) = k ^ (k - 1) := by
              rw [show k ^ (k - 1) = k ^ ((k - 2) + 1) by congr 1; omega, pow_succ']
            rw [h1]
    linarith
  omega

private lemma five_pow_mul_factorial_le {L : ℕ} (hL : 32 ≤ L) :
    5 ^ L * L.factorial ≤ 2 ^ L * L ^ L := by
  induction L with
  | zero => omega
  | succ k ih =>
    by_cases h32 : k = 31
    · subst h32; norm_num
    · have ih' := ih (by omega)
      have hbern := five_mul_pow_le_two_succ_pow (k := k) (by omega)
      rw [pow_succ 5 k, Nat.factorial_succ, pow_succ 2 k, pow_succ (k + 1) k]
      calc 5 ^ k * 5 * ((k + 1) * k.factorial)
          = (k + 1) * (5 * (5 ^ k * k.factorial)) := by ring
        _ ≤ (k + 1) * (5 * (2 ^ k * k ^ k)) := by gcongr
        _ = (k + 1) * 2 ^ k * (5 * k ^ k) := by ring
        _ ≤ (k + 1) * 2 ^ k * (2 * (k + 1) ^ k) := by gcongr
        _ = 2 ^ k * 2 * ((k + 1) ^ k * (k + 1)) := by ring

private lemma five_mul_sub_pow_le_two_choose {d L : ℕ} (hL : 32 ≤ L) (hLd : L ≤ d) :
    (5 * (d - L)) ^ L ≤ (2 * L) ^ L * Nat.choose d L := by
  have hdesc : (d - L) ^ L ≤ d.descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    have h1 : (d - L) ^ L = ∏ _i ∈ Finset.range L, (d - L) := by simp
    rw [h1]
    exact Finset.prod_le_prod' fun i hi => by simp only [Finset.mem_range] at hi; omega
  have hfac := five_pow_mul_factorial_le hL
  calc (5 * (d - L)) ^ L = 5 ^ L * (d - L) ^ L := mul_pow 5 (d - L) L
    _ ≤ 5 ^ L * d.descFactorial L := Nat.mul_le_mul_left _ hdesc
    _ = (5 ^ L * L.factorial) * Nat.choose d L := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ (2 ^ L * L ^ L) * Nat.choose d L := Nat.mul_le_mul_right _ hfac
    _ = (2 * L) ^ L * Nat.choose d L := by rw [mul_pow]

private lemma unique_len_lt_three_fifths {b c d : ℕ} (hb50 : 50 ≤ b) (hb300 : b ≤ 300)
    (hc : 2 * b < c) (hcd : c ≤ d) (hlen : d - c + 1 < b)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    5 * (d - c) < 3 * b := by
  by_contra hbig
  push Not at hbig
  let L := d - c + 1
  let L0 := (3 * b) / 5 + 1
  have hL0_le_L : L0 ≤ L := by omega
  have h2L_le_d : 2 * L ≤ d := by omega
  have hch_lcm : L * Nat.choose d L ≤ Nat.lcmUpto b :=
    choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
  have hch_mono1 : Nat.choose (2 * b + L0) L0 ≤ Nat.choose d L0 :=
    Nat.choose_le_choose L0 (by omega)
  have hch_mono2 : Nat.choose d L0 ≤ Nat.choose d L :=
    choose_le_choose_of_two_mul_le hL0_le_L h2L_le_d
  have hL0_ch : L0 * Nat.choose (2 * b + L0) L0 ≤ 3 ^ b := by
    calc L0 * Nat.choose (2 * b + L0) L0
        ≤ L * Nat.choose d L := Nat.mul_le_mul hL0_le_L (hch_mono1.trans hch_mono2)
      _ ≤ Nat.lcmUpto b := hch_lcm
      _ ≤ 3 ^ b := lcmUpto_le_three_pow hb50 hb300
  by_cases hb52 : b < 52
  · have hb_cases : b = 50 ∨ b = 51 := by omega
    rcases hb_cases with rfl | rfl
    · have h50 : 31 * Nat.choose 131 31 ≤ 3 ^ 50 := by simpa [L0] using hL0_ch
      have hdesc : Nat.factorial 31 * Nat.choose 131 31 = Nat.descFactorial 131 31 :=
        (Nat.descFactorial_eq_factorial_mul_choose 131 31).symm
      have hprod : (∏ i ∈ Finset.range 31, (131 - i)) = Nat.descFactorial 131 31 :=
        (Nat.descFactorial_eq_prod_range 131 31).symm
      have hgt : Nat.factorial 31 * 3 ^ 50 < 31 * Nat.descFactorial 131 31 := by
        have hlo : 101 ^ 31 ≤ Nat.descFactorial 131 31 := by
          rw [← hprod]
          have : 101 ^ 31 = ∏ _i ∈ Finset.range 31, 101 := by simp
          rw [this]
          exact Finset.prod_le_prod' fun i hi => by simp only [Finset.mem_range] at hi; omega
        have hval : Nat.factorial 31 * 3 ^ 50 < 31 * 101 ^ 31 := by
          have hf : Nat.factorial 31 < 83 * 10 ^ 32 := by decide
          have h3 : 3 ^ 50 < 72 * 10 ^ 22 := by norm_num
          have h101 : 136 * 10 ^ 60 < 101 ^ 31 := by norm_num
          calc Nat.factorial 31 * 3 ^ 50 < (83 * 10 ^ 32) * (72 * 10 ^ 22) := Nat.mul_lt_mul'' hf h3
            _ < 31 * (136 * 10 ^ 60) := by norm_num
            _ < 31 * 101 ^ 31 := Nat.mul_lt_mul_of_pos_left h101 (by norm_num)
        exact lt_of_lt_of_le hval (Nat.mul_le_mul_left 31 hlo)
      have hle : 31 * Nat.descFactorial 131 31 ≤ Nat.factorial 31 * 3 ^ 50 := by
        calc 31 * Nat.descFactorial 131 31 = Nat.factorial 31 * (31 * Nat.choose 131 31) := by
              rw [← hdesc]; ring
          _ ≤ Nat.factorial 31 * 3 ^ 50 := Nat.mul_le_mul_left _ h50
      omega
    · have h51 : 31 * Nat.choose 133 31 ≤ 3 ^ 51 := by simpa [L0] using hL0_ch
      have hdesc : Nat.factorial 31 * Nat.choose 133 31 = Nat.descFactorial 133 31 :=
        (Nat.descFactorial_eq_factorial_mul_choose 133 31).symm
      have hprod : (∏ i ∈ Finset.range 31, (133 - i)) = Nat.descFactorial 133 31 :=
        (Nat.descFactorial_eq_prod_range 133 31).symm
      have hgt : Nat.factorial 31 * 3 ^ 51 < 31 * Nat.descFactorial 133 31 := by
        have hlo : 103 ^ 31 ≤ Nat.descFactorial 133 31 := by
          rw [← hprod]
          have : 103 ^ 31 = ∏ _i ∈ Finset.range 31, 103 := by simp
          rw [this]
          exact Finset.prod_le_prod' fun i hi => by simp only [Finset.mem_range] at hi; omega
        have hval : Nat.factorial 31 * 3 ^ 51 < 31 * 103 ^ 31 := by
          have hf : Nat.factorial 31 < 83 * 10 ^ 32 := by decide
          have h3 : 3 ^ 51 < 22 * 10 ^ 23 := by norm_num
          have h103 : 24 * 10 ^ 61 < 103 ^ 31 := by norm_num
          calc Nat.factorial 31 * 3 ^ 51 < (83 * 10 ^ 32) * (22 * 10 ^ 23) := Nat.mul_lt_mul'' hf h3
            _ < 31 * (24 * 10 ^ 61) := by norm_num
            _ < 31 * 103 ^ 31 := Nat.mul_lt_mul_of_pos_left h103 (by norm_num)
        exact lt_of_lt_of_le hval (Nat.mul_le_mul_left 31 hlo)
      have hle : 31 * Nat.descFactorial 133 31 ≤ Nat.factorial 31 * 3 ^ 51 := by
        calc 31 * Nat.descFactorial 133 31 = Nat.factorial 31 * (31 * Nat.choose 133 31) := by
              rw [← hdesc]; ring
          _ ≤ Nat.factorial 31 * 3 ^ 51 := Nat.mul_le_mul_left _ h51
      omega
  · have hL0_ge32 : 32 ≤ L0 := by omega
    have hpow_le : (5 * b) ^ L0 ≤ L0 ^ L0 * 3 ^ b := by
      have h1 := five_mul_sub_pow_le_two_choose (d := 2 * b + L0) (L := L0) hL0_ge32 (by omega)
      have hsub : 2 * b + L0 - L0 = 2 * b := by omega
      rw [hsub] at h1
      have h2L : (5 * (2 * b)) ^ L0 = 2 ^ L0 * (5 * b) ^ L0 := by
        rw [show 5 * (2 * b) = 2 * (5 * b) by ring, mul_pow]
      rw [h2L, mul_pow 2 L0 L0] at h1
      have hcancel : (5 * b) ^ L0 ≤ L0 ^ L0 * Nat.choose (2 * b + L0) L0 :=
        Nat.le_of_mul_le_mul_left (by simpa [mul_assoc] using h1) (pow_pos (by norm_num : 0 < 2) L0)
      calc (5 * b) ^ L0 ≤ L0 ^ L0 * Nat.choose (2 * b + L0) L0 := hcancel
        _ ≤ L0 ^ L0 * (L0 * Nat.choose (2 * b + L0) L0) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ L0 ^ L0 * 3 ^ b := Nat.mul_le_mul_left _ hL0_ch
    have hcube : 243 * L0 ^ 3 ≤ (5 * b) ^ 3 := by
      have h5L0 : 5 * L0 ≤ 3 * b + 5 := by omega
      have hb52' : 52 ≤ b := by omega
      have h1 : (5 * L0) ^ 3 ≤ (3 * b + 5) ^ 3 := Nat.pow_le_pow_left h5L0 3
      have h2 : 243 * (3 * b + 5) ^ 3 ≤ 125 * (5 * b) ^ 3 := by
        zify at hb52' ⊢
        nlinarith [sq_nonneg ((b : ℤ) - 52)]
      have h3 : 125 * (243 * L0 ^ 3) ≤ 125 * (5 * b) ^ 3 := by
        calc 125 * (243 * L0 ^ 3) = 243 * (5 * L0) ^ 3 := by ring
          _ ≤ 243 * (3 * b + 5) ^ 3 := Nat.mul_le_mul_left 243 h1
          _ ≤ 125 * (5 * b) ^ 3 := h2
      exact Nat.le_of_mul_le_mul_left h3 (by norm_num)
    have h3b_le : 3 * b < 5 * L0 := by omega
    have h3pow_lt : 3 ^ (3 * b) < 243 ^ L0 := by
      calc 3 ^ (3 * b) < 3 ^ (5 * L0) := Nat.pow_lt_pow_right (by norm_num) h3b_le
        _ = (3 ^ 5) ^ L0 := by rw [pow_mul]
        _ = 243 ^ L0 := by norm_num
    have hgt : (L0 ^ L0 * 3 ^ b) ^ 3 < ((5 * b) ^ L0) ^ 3 := by
      calc (L0 ^ L0 * 3 ^ b) ^ 3
          = (L0 ^ 3) ^ L0 * 3 ^ (3 * b) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show L0 * 3 = 3 * L0 by ring,
              show b * 3 = 3 * b by ring]
        _ < (L0 ^ 3) ^ L0 * 243 ^ L0 :=
            Nat.mul_lt_mul_of_pos_left h3pow_lt (pow_pos (pow_pos (by omega) 3) L0)
        _ = (243 * L0 ^ 3) ^ L0 := by rw [mul_comm, mul_pow]
        _ ≤ ((5 * b) ^ 3) ^ L0 := Nat.pow_le_pow_left hcube L0
        _ = ((5 * b) ^ L0) ^ 3 := by rw [← pow_mul, ← pow_mul, show 3 * L0 = L0 * 3 by ring]
    have hle3 : ((5 * b) ^ L0) ^ 3 ≤ (L0 ^ L0 * 3 ^ b) ^ 3 := Nat.pow_le_pow_left hpow_le 3
    exact not_lt.mpr hle3 hgt

private lemma exists_prime_three_fifths {b : ℕ} (hb50 : 50 ≤ b) (hb300 : b ≤ 300) :
    ∃ q : ℕ, q.Prime ∧ 3 * b < 5 * q ∧ q ≤ b := by
  by_cases h1 : b ≤ 78
  · exact ⟨47, by norm_num, by omega, by omega⟩
  by_cases h2 : b ≤ 131
  · exact ⟨79, by norm_num, by omega, by omega⟩
  by_cases h3 : b ≤ 218
  · exact ⟨131, by norm_num, by omega, by omega⟩
  · exact ⟨211, by norm_num, by omega, by omega⟩

private lemma d_ge_of_sq_dvd_local {q y d : ℕ} (hq : q.Prime) (hyd : y ≤ d)
    (hqy : q ∣ y) (hy_pos : 0 < y) (hsq : q ^ 2 ∣ q + y) :
    q * (q - 1) ≤ d := by
  obtain ⟨m, rfl⟩ := hqy
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hy_pos
    exact Nat.lt_irrefl 0 hy_pos
  have hq2 : q * q ∣ q * (1 + m) := by
    simpa [pow_two, mul_add] using hsq
  have hqm : q ∣ 1 + m := (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2
  have hq_le : q ≤ 1 + m := Nat.le_of_dvd (by omega) hqm
  have hm_ge : q - 1 ≤ m := by omega
  calc q * (q - 1) ≤ q * m := Nat.mul_le_mul_left q hm_ge
    _ ≤ d := hyd

private lemma len_bound_r4_small :
    (List.range 30).all (fun i =>
      let b := i + 50
      let L0 := b / 5 + 1
      let dmin := (3 * b * (3 * b - 5) + 24) / 25
      decide (L0 ^ L0 * 3 ^ b < L0 * (2 * (dmin - L0)) ^ L0)) = true := by
  decide

private lemma len_le_fifth_b_r4 {b c d : ℕ} (hb50 : 50 ≤ b) (hb300 : b ≤ 300)
    (hc : 2 * b < c) (hcd : c ≤ d) (hlen : 5 * (d - c) < 3 * b)
    (hquad : 3 * b * (3 * b - 5) ≤ 25 * d)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    5 * (d - c + 1) ≤ b := by
  by_contra hbig
  push Not at hbig
  let L := d - c + 1
  let L0 := b / 5 + 1
  let dmin := (3 * b * (3 * b - 5) + 24) / 25
  have hL0_le_L : L0 ≤ L := by omega
  have hL0_ge11 : 11 ≤ L0 := by omega
  have hdmin_le_d : dmin ≤ d := by omega
  have h25dmin : 3 * b * (3 * b - 5) ≤ 25 * dmin := by omega
  have h2L_le_dmin : 2 * L ≤ dmin := by
    have h5L : 5 * L ≤ 3 * b + 5 := by omega
    zify [show 5 ≤ 3 * b by omega] at h25dmin
    nlinarith
  have hch_lcm : L * Nat.choose d L ≤ Nat.lcmUpto b :=
    choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
  have hch_mono1 : Nat.choose dmin L ≤ Nat.choose d L :=
    Nat.choose_le_choose L hdmin_le_d
  have hch_mono2 : Nat.choose dmin L0 ≤ Nat.choose dmin L :=
    choose_le_choose_of_two_mul_le hL0_le_L h2L_le_dmin
  have hL0_ch : L0 * Nat.choose dmin L0 ≤ 3 ^ b := by
    calc L0 * Nat.choose dmin L0 ≤ L * Nat.choose d L := Nat.mul_le_mul hL0_le_L (hch_mono2.trans hch_mono1)
      _ ≤ Nat.lcmUpto b := hch_lcm
      _ ≤ 3 ^ b := lcmUpto_le_three_pow hb50 hb300
  have hpow_le : L0 * (2 * (dmin - L0)) ^ L0 ≤ L0 ^ L0 * 3 ^ b := by
    have h1 := two_mul_sub_pow_le_choose (d := dmin) (L := L0) (by omega) (by omega)
    calc L0 * (2 * (dmin - L0)) ^ L0
        ≤ L0 * (L0 ^ L0 * Nat.choose dmin L0) := Nat.mul_le_mul_left _ h1
      _ = L0 ^ L0 * (L0 * Nat.choose dmin L0) := by ring
      _ ≤ L0 ^ L0 * 3 ^ b := Nat.mul_le_mul_left _ hL0_ch
  by_cases h80 : b < 80
  · have hmem : b - 50 ∈ List.range 30 := List.mem_range.mpr (by omega)
    have hrow := List.all_eq_true.mp len_bound_r4_small (b - 50) hmem
    have hb_eq : b - 50 + 50 = b := by omega
    simp only [hb_eq, decide_eq_true_eq] at hrow
    exact not_lt.mpr hpow_le hrow
  · have hge243 : 243 * L0 ≤ 2 * (dmin - L0) := by
      have h5L0 : 5 * L0 ≤ b + 5 := by omega
      have hb80 : 80 ≤ b := by omega
      have hL0d : L0 ≤ dmin := by omega
      zify [show 5 ≤ 3 * b by omega, hL0d] at h25dmin h5L0 hb80 ⊢
      nlinarith
    have hb_lt_5L0 : b < 5 * L0 := by omega
    have h3_le : 3 ^ b < 243 ^ L0 := by
      calc 3 ^ b < 3 ^ (5 * L0) := Nat.pow_lt_pow_right (by norm_num) hb_lt_5L0
        _ = (3 ^ 5) ^ L0 := by rw [pow_mul]
        _ = 243 ^ L0 := by norm_num
    have hgt : L0 ^ L0 * 3 ^ b < L0 * (2 * (dmin - L0)) ^ L0 := by
      have hpow_gt : 3 ^ b * L0 ^ L0 < (243 * L0) ^ L0 := by
        rw [mul_pow]
        exact Nat.mul_lt_mul_of_pos_right h3_le (pow_pos (by omega) L0)
      calc L0 ^ L0 * 3 ^ b = 3 ^ b * L0 ^ L0 := mul_comm _ _
        _ < (243 * L0) ^ L0 := hpow_gt
        _ ≤ (2 * (dmin - L0)) ^ L0 := Nat.pow_le_pow_left hge243 L0
        _ ≤ L0 * (2 * (dmin - L0)) ^ L0 := Nat.le_mul_of_pos_left _ (by omega)
    exact not_lt.mpr hpow_le hgt

-- ============================================================================
-- Section 5: Reduction subgoals H1, H2, and assembly theorem main
-- ============================================================================

/-- Singleton case `c = d` for `50 ≤ b ≤ 300` (R4 branch): a single `b`-power-smooth
integer `y ∣ Nat.lcmUpto b` with `3 * b * (3 * b - 5) ≤ 25 * y` cannot satisfy
`p ^ 2 ∣ p + y` for every prime `p ∈ (3b/5, b]`. -/
def H1 : Prop :=
  ∀ b y : ℕ, b ≤ 300 → 50 ≤ b → 2 * b < y →
    3 * b * (3 * b - 5) ≤ 25 * y →
    y ∣ Nat.lcmUpto b →
    (∀ p : ℕ, p.Prime → p ^ padicValNat p y ≤ b) →
    (∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b → p ∣ y ∧ p ^ 2 ∣ p + y) → False

/-- Multi-element case `c < d` for `50 ≤ b ≤ 300` (R4 branch): uniqueness discharged
unconditionally, interval tightened >5x to `5 * (d - c + 1) ≤ b`, and carrying both
`3 * b * (3 * b - 5) ≤ 25 * d` and `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`. -/
def H2 : Prop :=
  ∀ b c d : ℕ, b ≤ 300 → 50 ≤ b → 2 * b < c → c < d → 5 * d < 6 * c →
    5 * (d - c + 1) ≤ b →
    3 * b * (3 * b - 5) ≤ 25 * d →
    (d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    (∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧ p ^ 2 ∣ p + y) → False

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1.H1 := by
  intro h1 h2 b c d hb300 hb50 hc hcd h56 hlen hsmooth hcov
  have huniq_len : 5 * (d - c) < 3 * b :=
    unique_len_lt_three_fifths hb50 hb300 hc hcd hlen hsmooth
  have hcov_sq : ∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧ p ^ 2 ∣ p + y := by
    intro p hp hlow hhigh
    obtain ⟨y, hy, hpy, huniq⟩ := hcov p hp hlow hhigh
    refine ⟨y, hy, hpy, huniq ?_⟩
    intro z hz hpz
    have hy_m := Finset.mem_Icc.mp hy
    have hz_m := Finset.mem_Icc.mp hz
    by_contra hne
    have hgap : p ≤ max z y - min z y := by
      have hdvd : p ∣ max z y - min z y := by
        rcases le_or_gt z y with h | h
        · rw [max_eq_right h, min_eq_left h]; exact Nat.dvd_sub hpy hpz
        · rw [max_eq_left h.le, min_eq_right h.le]; exact Nat.dvd_sub hpz hpy
      exact Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨q, hq, hqlow, hqhigh⟩ := exists_prime_three_fifths hb50 hb300
  obtain ⟨yq, hyq, hqyq, hqsq⟩ := hcov_sq q hq hqlow hqhigh
  have hyq_m := Finset.mem_Icc.mp hyq
  have hqbound : q * (q - 1) ≤ d :=
    d_ge_of_sq_dvd_local hq hyq_m.2 hqyq (by omega) hqsq
  have hquad : 3 * b * (3 * b - 5) ≤ 25 * d := by
    have h1q : 3 * b ≤ 5 * q := by omega
    have h2q : 3 * b - 5 ≤ 5 * (q - 1) := by omega
    calc 3 * b * (3 * b - 5) ≤ 5 * q * (5 * (q - 1)) := Nat.mul_le_mul h1q h2q
      _ = 25 * (q * (q - 1)) := by ring
      _ ≤ 25 * d := Nat.mul_le_mul_left 25 hqbound
  by_cases heq : c = d
  · subst heq
    have hsm_c : ∀ p : ℕ, p.Prime → p ^ padicValNat p c ≤ b :=
      fun p hp => hsmooth c (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) p hp
    have hdvd : c ∣ Nat.lcmUpto b := single_dvd_lcmUpto (by omega) hsm_c
    refine h1 b c hb300 hb50 hc hquad hdvd hsm_c ?_
    intro p hp hlow hhigh
    obtain ⟨y, hy, hpy, hpsq⟩ := hcov_sq p hp hlow hhigh
    simp only [Finset.mem_Icc] at hy
    have : y = c := by omega
    rw [← this]
    exact ⟨hpy, hpsq⟩
  · have hlt : c < d := lt_of_le_of_ne hcd heq
    have h5 := len_le_fifth_b_r4 hb50 hb300 hc hcd huniq_len hquad hsmooth
    have hch := choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
    exact h2 b c d hb300 hb50 hc hlt h56 h5 hquad hch hsmooth hcov_sq

end OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H1_R1

namespace Child0

-- Credit: @damred
-- In each interval choose a common multiple L of 1,...,b and a product
-- P of admissible primes. Write L = y*z. The given congruences fix y
-- modulo P^2, and multiplying them by z fixes z modulo P. Since
-- L < 121 P^3, one of these two residue classes needs only 11 trials.

namespace SingletonDivisor

private def product : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * product ps

private def valid (lo hi L R S : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    decide (p.Prime ∧ 3*hi < 5*p ∧ p ≤ lo ∧
        p.Coprime (product ps) ∧ (p^2).Coprime ((product ps)^2) ∧
        p^2 ∣ p + R ∧ p^2 ∣ p*S + L) && valid lo hi L R S ps

private theorem combine {lo hi L R S y z : ℕ} (ps : List ℕ)
    (hz : L = y * z) (v : valid lo hi L R S ps = true)
    (hp : ∀ p : ℕ, p.Prime → 3*hi < 5*p → p ≤ lo → p^2 ∣ p + y) :
    y ≡ R [MOD (product ps)^2] ∧ z ≡ S [MOD product ps] := by
  induction ps with
  | nil =>
    change y % 1 = R % 1 ∧ z % 1 = S % 1
    omega
  | cons p ps ih =>
    rw [valid] at v
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨hpr, hhi, hlo, hco, hsq, hR, hS⟩ := of_decide_eq_true head
    obtain ⟨iy, iz⟩ := ih tail
    have h := hp p hpr hhi hlo
    have hy : y ≡ R [MOD p^2] :=
      Nat.ModEq.add_left_cancel' p (h.modEq_zero_nat.trans hR.modEq_zero_nat.symm)
    have h' : p^2 ∣ p*z + L := by
      rw [hz, ← Nat.add_mul]
      exact dvd_mul_of_dvd_left h z
    have hm : p*z ≡ p*S [MOD p^2] :=
      Nat.ModEq.add_right_cancel' L (h'.modEq_zero_nat.trans hS.modEq_zero_nat.symm)
    have hs : z ≡ S [MOD p] := by
      rw [Nat.ModEq, Nat.pow_two, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hm
      exact Nat.eq_of_mul_eq_mul_left hpr.pos hm
    rw [product, Nat.mul_pow]
    exact ⟨(Nat.modEq_and_modEq_iff_modEq_mul hsq).mp ⟨hy, iy⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨hs, iz⟩⟩

private theorem large {L a r m : ℕ} (ha : a ∣ L) (hr : a ≡ r [MOD m])
    (h : ∀ i : Fin 11, ¬ (r % m + m*i.val) ∣ L) : m*11 ≤ a := by
  have he : a % m + m*(a/m) = a := Nat.mod_add_div a m
  have hq : 11 ≤ a/m := by
    apply Nat.le_of_not_gt
    intro ht
    apply h ⟨a/m, ht⟩
    change (r % m + m*(a/m)) ∣ L
    rw [← (show a % m = r % m from hr), he]
    exact ha
  have := Nat.mul_le_mul_left m hq
  omega

private def cert (lo hi L R S : ℕ) (ps : List ℕ) : Prop :=
  valid lo hi L R S ps = true ∧
  (∀ i : Fin hi, i.val + 1 ∣ L) ∧
  (∀ i : Fin 11, ¬ (R % (product ps)^2 + (product ps)^2*i.val) ∣ L) ∧
  (∀ i : Fin 11, ¬ (S % product ps + product ps*i.val) ∣ L) ∧
  L < ((product ps)^2*11) * (product ps*11)

private theorem band {lo hi L R S b y : ℕ} {ps : List ℕ} (hc : cert lo hi L R S ps)
    (hy : y ∣ Nat.lcmUpto b)
    (hp : ∀ p : ℕ, p.Prime → 3*b < 5*p → p ≤ b → p ∣ y ∧ p^2 ∣ p + y)
    (hl : lo ≤ b) (hu : b ≤ hi) : False := by
  obtain ⟨v, hd, ht, ht', hb⟩ := hc
  have hL : Nat.lcmUpto b ∣ L := by
    apply Finset.lcm_dvd
    intro i hi'
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi'
    have h := hd ⟨i-1, by omega⟩
    change i - 1 + 1 ∣ L at h
    rw [Nat.sub_add_cancel h1] at h
    exact h
  have hyl := Nat.dvd_trans hy hL
  obtain ⟨z, hz⟩ := hyl
  have hzl : z ∣ L := ⟨y, hz.trans (Nat.mul_comm _ _)⟩
  obtain ⟨my, mz⟩ := combine ps hz v (fun p hpr hhi hlo =>
    (hp p hpr (by omega) (by omega)).2)
  exact (Nat.not_le_of_lt hb) ((Nat.mul_le_mul (large (Nat.dvd_trans hy hL) my ht)
    (large hzl mz ht')).trans (Nat.le_of_eq hz.symm))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block50 : cert 50 52
    3099044504245996706400
    5753062265358
    2135906
    [37, 41, 43, 47] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block53 : cert 53 60
    9690712164777231700912800
    22094529051720508
    23002515
    [37, 41, 43, 47, 53] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block61 : cert 61 68
    79211881234889091923261227200
    216588241664255253345
    1075132433
    [41, 43, 47, 53, 59, 61] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block69 : cert 69 71
    5624043567677125526551547131200
    1846779125848688140
    25448444059
    [43, 47, 53, 59, 61, 67] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block72 : cert 72 78
    410555180440430163438262940577600
    1745209196374963413228
    40732949732
    [47, 53, 59, 61, 67, 71] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block79 : cert 79 88
    8076030954443701744994070304101969600
    650279893935929995450431
    230607518720
    [53, 59, 61, 67, 71, 73, 79] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block89 : cert 89 100
    69720375229712477164533808935312303556800
    104027854005136369001968826
    4676247479984
    [61, 67, 71, 73, 79, 83, 89] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block101 : cert 101 108
    77607213796072782293863037935883766647448772800
    1276778443121601093785753102342
    1391752077155554
    [67, 71, 73, 79, 83, 89, 97, 101] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block109 : cert 109 121
    10514768575588513054648621420819083891762891880353600
    90177750667229460846324418933005735
    214393871792518603
    [73, 79, 83, 89, 97, 101, 103, 107, 109] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block122 : cert 122 130
    13353756090997411579403749204440236542538872688049072000
    111829065886887036221932939659338514
    564952502607994152
    [79, 83, 89, 97, 101, 103, 107, 109, 113] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block131 : cert 131 138
    239659860565130545615559086972088925228945148132416695184000
    26405191780093047201416186562747155364586
    13181907488328022386
    [83, 89, 97, 101, 103, 107, 109, 113, 127, 131] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block139 : cert 139 150
    4963595372164418730243844250278933730416682962970482173955824000
    44953713039867451296163084421946675696957
    152587761834796775504
    [97, 101, 103, 107, 109, 113, 127, 131, 137, 139] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block151 : cert 151 166
    19180528744528005598576202949542117157359093389512019006369227289584000
    729223885598984900913553223168891329365267897
    82559138474663666048780
    [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block167 : cert 167 178
    7203880527456061926730046032397876988312400372513092634469173493103827472000
    628460659731667712954676284973688200536228942701872
    7789019617943603075263303
    [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block179 : cert 179 181
    233398525209048950364126761403658816544333459669051688264166752003070906265328000
    110512288244071964741083661802208470865636883377225360469
    525567480951131370310132896
    [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block182 : cert 182 190
    233398525209048950364126761403658816544333459669051688264166752003070906265328000
    2363124617713006259597095389205672206009414226196371
    88792802348432450736935363
    [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block191 : cert 191 198
    1694942657451890777082742546707745765991931571784709719742949858880572955078780854608000
    926746005228292841842035305921922482622593408497838289438
    15923390935620060968424136002
    [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block199 : cert 199 226
    15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000
    139769039813038005668250147658247496988437709587855706265001539
    14326949452082765044633963648415
    [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block227 : cert 227 240
    45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000
    45828531180344053621114382703302512805215895993154582168359989584427
    7473164502917896672522688670836286
    [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block241 : cert 241 262
    4285344137372231566616365249206531035019473398789780525438551598725494569614018464395658307122505077932281312000
    38088358539674207762634306496646982500237305337626440097227918200478894923
    3648522674390165074234472650193194312
    [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block263 : cert 263 278
    22758455867693502107120707756904220003315214360678005312879915227694429505545426681153113044812707729207780780605464288000
    386184089089467377258164147904351714958432216253576391414227812238595370079999832471
    385706713705145312305484281360458870193954
    [167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block279 : cert 279 298
    9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000
    194349894425206053011646383685984468489849458745369216549475273080754718170527243304719553
    57960441454037674047493171223159819502163807
    [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block299 : cert 299 300
    9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000
    3236366148922747780711646685773576136274123097306506033819335457311638413756955450097058547788011903
    5880571012447525416726393738019114756514151274747
    [181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] := by
  unfold cert
  decide +kernel

end SingletonDivisor

open SingletonDivisor

set_option maxHeartbeats 1500000 in
theorem result : OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H1_R1.H1 := by
  intro b y htop hbot _ _ hy _ hp
  by_cases hu50 : b ≤ 52
  · exact band block50 hy hp (by omega) hu50
  by_cases hu53 : b ≤ 60
  · exact band block53 hy hp (by omega) hu53
  by_cases hu61 : b ≤ 68
  · exact band block61 hy hp (by omega) hu61
  by_cases hu69 : b ≤ 71
  · exact band block69 hy hp (by omega) hu69
  by_cases hu72 : b ≤ 78
  · exact band block72 hy hp (by omega) hu72
  by_cases hu79 : b ≤ 88
  · exact band block79 hy hp (by omega) hu79
  by_cases hu89 : b ≤ 100
  · exact band block89 hy hp (by omega) hu89
  by_cases hu101 : b ≤ 108
  · exact band block101 hy hp (by omega) hu101
  by_cases hu109 : b ≤ 121
  · exact band block109 hy hp (by omega) hu109
  by_cases hu122 : b ≤ 130
  · exact band block122 hy hp (by omega) hu122
  by_cases hu131 : b ≤ 138
  · exact band block131 hy hp (by omega) hu131
  by_cases hu139 : b ≤ 150
  · exact band block139 hy hp (by omega) hu139
  by_cases hu151 : b ≤ 166
  · exact band block151 hy hp (by omega) hu151
  by_cases hu167 : b ≤ 178
  · exact band block167 hy hp (by omega) hu167
  by_cases hu179 : b ≤ 181
  · exact band block179 hy hp (by omega) hu179
  by_cases hu182 : b ≤ 190
  · exact band block182 hy hp (by omega) hu182
  by_cases hu191 : b ≤ 198
  · exact band block191 hy hp (by omega) hu191
  by_cases hu199 : b ≤ 226
  · exact band block199 hy hp (by omega) hu199
  by_cases hu227 : b ≤ 240
  · exact band block227 hy hp (by omega) hu227
  by_cases hu241 : b ≤ 262
  · exact band block241 hy hp (by omega) hu241
  by_cases hu263 : b ≤ 278
  · exact band block263 hy hp (by omega) hu263
  by_cases hu279 : b ≤ 298
  · exact band block279 hy hp (by omega) hu279
  exact band block299 hy hp (by omega) htop

end Child0

namespace Child1

-- Credit: @mjkang-estrella
-- Erdős & Graham, problem 288, https://www.erdosproblems.com/288
-- Formal Conjectures and reductions by @MBimrose and @justinehler
-- https://lefttosolve.com/p/Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H1.R1.H2
-- Related singleton CRT calculation by @damred at
-- https://lefttosolve.com/p/Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H1.R1.H1
--
-- Write L for the window length, M for a common multiple of 1,...,b.
-- On a cell i < L ≤ u, the binomial bound gives c^(i+1) ≤ i! M.
-- Each selected p would give an offset j < u with c+j = -p mod p².
-- Choose weights w with P dividing each w p² and sum w = -1 mod P.
-- Then c = sum w(p+j) mod P. Split this sum into two parts X,Y.
-- In the sorted merge of X residues (also shifted by P) with P minus
-- Y residues, check every point misses all half-open intervals of length B.
-- Unlike the narrower prime band case (our proof at
-- https://lefttosolve.com/p/Erdos288.erdos_288.R3.H2.R3.H2.R1.H3.R1.H1.R1.H2)
-- this needs no smoothness condition after the binomial bound and
-- works for every window length from 2 to b.
-- All interval covers, weights and residue computations are checked below.

namespace E288Window

private def total : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,w) :: ps => w + total ps

private def legal (lo hi P : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,w) :: ps => decide (p.Prime ∧ p ≤ lo ∧ 3*hi < 5*p ∧ P ∣ w * p^2) && legal lo hi P ps

private abbrev Piece := List (ℕ × ℕ)
private abbrev Event := ℕ × Bool

private def sums (u : ℕ) : Piece → List ℕ
  | [] => [0]
  | (p,w) :: ps => (List.range u).flatMap fun j =>
      (sums u ps).map fun x => w * (p+j) + x

private lemma produce {lo hi P c u : ℕ}
    (hits : ∀ p : ℕ, p.Prime → p ≤ lo → 3*hi < 5*p → ∃ j < u, p^2 ∣ p + (c+j))
    (ps : Piece) (val : legal lo hi P ps = true) :
    ∃ t ∈ sums u ps, P ∣ t + total ps * c := by
  induction ps with
  | nil => exact ⟨0, by simp [sums], by simp [total]⟩
  | cons x ps ih =>
    obtain ⟨p,w⟩ := x
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at val
    obtain ⟨⟨hp,hl,hh,hw⟩,vs⟩ := val
    obtain ⟨j,hj,hd⟩ := hits p hp hl hh
    obtain ⟨s,hs,hdiv⟩ := ih vs
    refine ⟨w * (p+j) + s, ?_, ?_⟩
    · simp only [sums, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨j,hj,s,hs,rfl⟩
    · rw [total, show w*(p+j)+s+(w+total ps)*c = w*(p+(c+j)) + (s+total ps*c) by ring]
      exact dvd_add (hw.trans (Nat.mul_dvd_mul_left _ hd)) hdiv

-- False events at z exclude [z,z+B). True events are points.
private def sweep (B : ℕ) : List Event → ℕ → ℕ → Bool
  | [], _, _ => true
  | (x,true) :: es, a, b => decide (a ≤ x) && sweep B es a (max b (x+1))
  | (z,false) :: es, a, b => decide (b ≤ z) && sweep B es (max a (z+B)) b

private lemma separate {B : ℕ} (es : List Event) (a b : ℕ) (ok : sweep B es a b = true) :
    (∀ x, (x,true) ∈ es → a ≤ x) ∧ (∀ z, (z,false) ∈ es → b ≤ z) ∧
    ∀ x z, (x,true) ∈ es → (z,false) ∈ es → x < z ∨ z+B ≤ x := by
  induction es generalizing a b with
  | nil => simp
  | cons t es ih =>
    obtain ⟨v,_|_⟩ := t
    · simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨ha,hb,h⟩ := ih _ _ ok.2
      refine ⟨fun x hx => le_trans (le_max_left _ _) (ha x (by simpa using hx)), ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with e|ht
        · simp at e; rw [e]; exact ok.1
        exact hb z ht
      · intro x z hx hz
        have hx' : (x,true) ∈ es := by simpa using hx
        rcases List.mem_cons.mp hz with e|ht
        · have := ha x hx'
          simp at e
          omega
        exact h x z hx' ht
    · simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨ha,hb,h⟩ := ih _ _ ok.2
      refine ⟨?_,fun z hz => le_trans (le_max_left _ _) (hb z (by simpa using hz)), ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with e|ht
        · simp at e; rw [e]; exact ok.1
        exact ha x ht
      · intro x z hx hz
        have hz' : (z,false) ∈ es := by simpa using hz
        rcases List.mem_cons.mp hx with e|ht
        · have := hb z hz'
          simp at e
          omega
        exact h x z ht hz'

private def events (P u : ℕ) (xs ys : Piece) : List Event :=
  ((sums u xs).flatMap fun x => [(x%P,true),(x%P+P,true)]) ++
  ((sums u ys).map fun y => (P-y%P,false))

-- Structural list operations. We only need to check that all events occur
-- in the sweep, so exhaustion of the depth parameter can simply append.
private def blend : ℕ → List Event → List Event → List Event
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if x.1 ≤ y.1 then x :: blend n xs (y::ys) else y :: blend n (x::xs) ys

private lemma mem_blend (x : Event) (n : ℕ) (xs ys : List Event) :
    x ∈ blend n xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [blend]
  | succ n ih =>
    cases xs with
    | nil => simp [blend]
    | cons a xs =>
      cases ys with
      | nil => simp [blend]
      | cons b ys =>
        rw [blend]
        split <;> simp only [List.mem_cons, ih] <;> tauto

private def arrange : ℕ → List Event → List Event
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::xs =>
    let l := x::y::xs
    let k := l.length / 2
    blend 20000 (arrange n (l.take k)) (arrange n (l.drop k))

private lemma mem_arrange (x : Event) (n : ℕ) (xs : List Event) :
    x ∈ arrange n xs ↔ x ∈ xs := by
  induction n generalizing xs with
  | zero => simp [arrange]
  | succ n ih =>
    rcases xs with _|⟨y,_|⟨z,xs⟩⟩
    · simp [arrange]
    · simp [arrange]
    · simp only [arrange, mem_blend, ih, ← List.mem_append, List.take_append_drop]

private def apart (B P u : ℕ) (xs ys : Piece) : Bool :=
  sweep B (arrange 16 (events P u xs ys)) 0 0

private lemma blocked {lo hi P B c u : ℕ}
    (hB : c < B) (hP : B ≤ P)
    (hits : ∀ p : ℕ, p.Prime → p ≤ lo → 3*hi < 5*p → ∃ j < u, p^2 ∣ p + (c+j))
    (xs ys : Piece) (vx : legal lo hi P xs = true) (vy : legal lo hi P ys = true)
    (hw : P ∣ total xs + total ys + 1)
    (ok : apart B P u xs ys = true) : False := by
  obtain ⟨x,hx,hxd⟩ := produce hits xs vx
  obtain ⟨y,hy,hyd⟩ := produce hits ys vy
  have cong : x+y ≡ c [MOD P] := by
    apply Nat.ModEq.add_right_cancel' ((total xs + total ys)*c)
    rw [show x+y+(total xs + total ys)*c = x+total xs*c+(y+total ys*c) by ring,
        show c+(total xs + total ys)*c = (total xs + total ys+1)*c by ring]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_add hxd hyd)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hw c)).symm
  have hp : 0 < P := by omega
  have hx' := Nat.mod_lt x hp
  have hy' := Nat.mod_lt y hp
  have eq : (x % P + y % P) % P = c := by
    rw [← Nat.add_mod]
    exact (show (x+y)%P = c%P from cong).trans (Nat.mod_eq_of_lt (by omega))
  have sep := (separate _ _ _ ok).2.2
  simp only [mem_arrange] at sep
  have rt : (P-y%P,false) ∈ events P u xs ys :=
    List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
  by_cases h : x%P + y%P < P
  · rw [Nat.mod_eq_of_lt h] at eq
    have hl : (x%P+P,true) ∈ events P u xs ys := by
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,by simp⟩)
    have := sep _ _ hl rt
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq
    have hl : (x%P,true) ∈ events P u xs ys := by
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,by simp⟩)
    have := sep _ _ hl rt
    omega

private lemma lower {c d k : ℕ} (hc : 2*(k+1) ≤ d) (hcd : c ≤ d-k) :
    c^(k+1) ≤ k.factorial * ((k+1)*d.choose (k+1)) := by
  calc
    _ ≤ (d+1-(k+1))^(k+1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ d.descFactorial (k+1) := Nat.pow_sub_le_descFactorial _ _
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]; ring

private lemma height {c d k i M : ℕ} (hc : 2*(k+1) ≤ d) (hcd : c ≤ d-k)
    (hk : (k+1)*d.choose (k+1) ≤ M) (hi : i ≤ k) :
    c^(i+1) ≤ i.factorial * M := by
  have hmono : d.choose (i+1) ≤ d.choose (k+1) := by
    clear hk hcd
    induction k with
    | zero => simp [Nat.eq_zero_of_le_zero hi]
    | succ n ih =>
      rcases eq_or_lt_of_le hi with e|e
      · rw [e]
      have step : d.choose (n+1) ≤ d.choose (n+1+1) := by
        have h := Nat.mul_le_mul_right (d.choose (n+1)) (show n+1+1 ≤ d-(n+1) by omega)
        rw [mul_comm (d-(n+1)), ← Nat.choose_succ_right_eq] at h
        exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using h) (Nat.succ_pos (n+1))
      exact (ih (by omega) (by omega)).trans step
  exact (lower (k:=i) (by omega) (by omega)).trans
    (Nat.mul_le_mul_left _ ((Nat.mul_le_mul (by omega) hmono).trans hk))

private def cell (lo hi M i u B P : ℕ) (ps : Piece × Piece) : Bool :=
  decide (i.factorial * M < B^(i+1) ∧ B ≤ P ∧ P ∣ total ps.1 + total ps.2 + 1) &&
  legal lo hi P ps.1 && legal lo hi P ps.2 && apart B P u ps.1 ps.2

private lemma cell_sound {lo hi M c d : ℕ}
    (hr : 2*(d-c+1) ≤ d)
    (hlcm : (d-c+1)*d.choose (d-c+1) ≤ M)
    (hits : ∀ p : ℕ, p.Prime → p ≤ lo → 3*hi < 5*p → ∃ y ∈ Finset.Icc c d, p^2 ∣ p + y)
    (i u B P : ℕ) (ps : Piece × Piece)
    (ok : cell lo hi M i u B P ps = true) (hl : i ≤ d-c) (hh : d-c < u) (hcd : c ≤ d) : False := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ht,hP,hw⟩,vx⟩,vy⟩,wk⟩ := ok
  have hB : c < B := by
    have hc := height (c:=c) hr (by omega) hlcm hl
    exact lt_of_not_ge fun h => (hc.trans_lt ht).not_ge (Nat.pow_le_pow_left h _)
  refine blocked hB hP ?_ ps.1 ps.2 vx vy hw wk
  · intro p hp hpl hph
    obtain ⟨y,hy,hd⟩ := hits p hp hpl hph
    simp only [Finset.mem_Icc] at hy
    exact ⟨y-c, by omega, by rwa [Nat.add_sub_of_le hy.1]⟩


private def multiple (hi M : ℕ) : Bool :=
  decide (0 < M) && (List.range hi).all fun i => M % (i+1) == 0

private lemma bounded {b hi M : ℕ} (hb : b ≤ hi)
    (ok : multiple hi M = true) :
    Nat.lcmUpto b ≤ M := by
  simp only [multiple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at ok
  have hd : Nat.lcmUpto b ∣ M := by
    apply Finset.lcm_dvd
    intro x hx
    simp only [Finset.mem_Icc] at hx
    change x ∣ M
    obtain _|x := x
    · omega
    exact Nat.dvd_of_mod_eq_zero (ok.2 x (by omega))
  exact Nat.le_of_dvd ok.1 hd

private abbrev Row := ℕ × ℕ × ℕ × Piece × Piece

private def stripe (lo hi M : ℕ) : ℕ → List Row → Bool
  | i, [] => decide (hi ≤ i)
  | i, (u,B,P,ps) :: tail => cell lo hi M i u B P ps && stripe lo hi M u tail

private theorem region {b c d : ℕ} (hc : 2*b < c) (hc' : c < d) (hu : d-c+1 ≤ b)
    (hch : (d-c+1)*d.choose (d-c+1) ≤ Nat.lcmUpto b)
    (hits : ∀ p : ℕ, p.Prime → p ≤ b → 3*b < 5*p → ∃ y ∈ Finset.Icc c d, p^2 ∣ p + y)
    (lo hi M : ℕ) (rs : List Row)
    (ok : (multiple hi M && stripe lo hi M 1 rs) = true)
    (hl : lo ≤ b) (hh : b ≤ hi) : False := by
  obtain ⟨om,os⟩ := Bool.and_eq_true_iff.mp ok
  have hm' := bounded hh om
  have ht : ∀ p : ℕ, p.Prime → p ≤ lo → 3*hi < 5*p → ∃ y ∈ Finset.Icc c d, p^2 ∣ p + y := by
    intro p hp h1 h2
    exact hits p hp (by omega) (by omega)
  suffices ∀ i, i ≤ d-c → stripe lo hi M i rs = true → False from this 1 (by omega) os
  clear os ok
  induction rs with
  | nil =>
    intro i h1 h2
    simp only [stripe, decide_eq_true_eq] at h2
    omega
  | cons row rs ih =>
    obtain ⟨u,B,P,ps⟩ := row
    intro i h1 h2
    simp only [stripe, Bool.and_eq_true] at h2
    rcases lt_or_ge (d-c) u with h|h
    · exact cell_sound (by omega) (hch.trans hm') ht i u B P ps h2.1 h1 h hc'.le
    · exact ih u h h2.2

private def box : ℕ → List (ℕ × ℕ × List Row) → Bool
  | lo, [] => decide (300 < lo)
  | lo, (hi,M,rs) :: tail =>
    (multiple hi M && stripe lo hi M 1 rs) && box (hi+1) tail

private theorem box_sound {b c d : ℕ} (hb : b ≤ 300) (hc : 2*b < c) (hc' : c < d)
    (hu : d-c+1 ≤ b) (hch : (d-c+1)*d.choose (d-c+1) ≤ Nat.lcmUpto b)
    (hits : ∀ p : ℕ, p.Prime → p ≤ b → 3*b < 5*p → ∃ y ∈ Finset.Icc c d, p^2 ∣ p + y)
    (rs : List (ℕ × ℕ × List Row)) (lo : ℕ) (hl : lo ≤ b) (ok : box lo rs = true) : False := by
  induction rs generalizing lo with
  | nil => simp only [box, decide_eq_true_eq] at ok; omega
  | cons row rs ih =>
    obtain ⟨hi,M,rows⟩ := row
    rw [box, Bool.and_eq_true] at ok
    rcases le_or_gt b hi with hh|hh
    · exact region hc hc' hu hch hits lo hi M rows ok.1 hl hh
    · exact ih _ hh ok.2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 25000000 in
private def cases288 : List (ℕ × ℕ × List Row) := [
  (58,164249358725037825439200,[
    (2,417728533579,9399479144449,[(47,7063438379260),(43,6400186177859)],[(41,27957998645),(37,5307375733133)]),
    (3,389770534933,9399479144449,[(47,7063438379260),(43,6400186177859)],[(41,27957998645),(37,5307375733133)]),
    (4,31007684,6865945321,[(47,5246589272)],[(43,1125138687),(41,494217361)]),
    (8,249565,4084441,[(47,2167028)],[(43,1917412)]),
    (58,2105,2209,[],[(47,2208)])]),
  (68,79211881234889091923261227200,[
    (2,395210572925802,67136099055684409,[(59,46923909509474337),(53,34105807530246227)],[(47,44068512281911450),(43,50070676364407139),(41,26239391481014073)]),
    (3,51390935847,39938190990889,[(59,36473286170651),(53,38530615017910)],[(47,16687618960883),(43,28123052823222)]),
    (4,853767405,21599886961,[(59,12676980483)],[(53,18016566447),(47,12506226991)]),
    (5,1615121,9778129,[(59,4525299)],[(53,5252829)]),
    (9,160059,9778129,[(59,4525299)],[(53,5252829)]),
    (68,3355,3481,[],[(59,3480)])]),
  (72,5624043567677125526551547131200,[
    (2,4465916175935892,360795202245263809,[(67,326475854649200622),(61,332676253400564399)],[(59,72656546042496389),(53,162094533724999262),(47,188482418918530754)]),
    (3,4617641012571,163329652442401,[(67,143209069283424),(61,137081027835963)],[(59,138180358070345),(53,71518502137470)]),
    (6,686390478,58145123689,[(67,55774761106)],[(61,32971300990),(59,27544185281)]),
    (9,282732,16703569,[(67,1544215)],[(61,15159353)]),
    (72,4351,4489,[],[(67,4488)])]),
  (88,8076030954443701744994070304101969600,[
    (2,49116902005968311025,4387604321760262397089,[(73,1915923298317907787207),(71,2953211954717827874097),(67,4143251218521219046839)],[(61,2808727087995954052638),(59,2207036819133070800719),(53,3522266908355070026855)]),
    (3,4035320934080438,1561980890623090921,[(73,934726413998318061),(71,1068071440186033407)],[(67,877896588781924347),(61,285446655636576680),(59,1519801573266420267)]),
    (4,6796462644,120590202121,[(73,42135289238)],[(71,40523666414),(67,37931246468)]),
    (7,980797048,120590202121,[(73,42135289238)],[(71,40523666414),(67,37931246468)]),
    (11,186436,26863489,[(73,13338486)],[(71,13525002)]),
    (88,5169,5329,[],[(73,5328)])]),
  (101,7041757898200960193617914702466542659236800,[
    (2,1192316831467162569258904,152813623477534302124833289,[(89,128563311053438781638667976),(83,132095387982104335774913955),(79,20029088928797157368709122)],[(73,122732653121382400655711480),(71,42803577931021312160338148),(67,7863654939476592512995431),(61,4353196476382326263163754)]),
    (3,201761777186741109,9148561213327181881,[(89,7498101173705348412),(83,7913525369460977911)],[(79,6636041758168907607),(73,2084134605550609646),(71,3313880733095702066)]),
    (4,1270541762637,1814830631487241,[(89,1035835031555841),(83,863816176607151)],[(79,1020969451554511),(73,709040603256978)]),
    (7,4773622239,340557446329,[(89,199837269352)],[(83,162492716807),(79,318784906498)]),
    (13,1956386,54567769,[(89,10099274)],[(83,44468494)]),
    (101,7732,7921,[],[(89,7920)])]),
  (111,8459186303771933270031071135011330564571916235200,[
    (2,23560417337415255912126416453,3941745856770902084631219565081,[(101,554108769592145239619759715354),(97,3441120253748133672352092412326),(89,2968376977103702933319684977365),(83,2567370251027875983994815240023)],[(79,2037505549422036552639050523466),(73,2328507404224957733612137209772),(71,1595152062648807826353439379640),(67,274842159315948396633898802377)]),
    (3,67162917116684110,32687115432610031761,[(101,26134311682027979516),(97,20448120037872531294)],[(89,10832429997550982625),(83,24530757263259379330),(79,16115727317119222517)]),
    (5,3518361970329,5237480441052721,[(101,4521761615954447),(97,996396002708510)],[(89,1320445453955597),(83,3636357809486887)]),
    (8,1028525918,760267156489,[(101,452836314364)],[(97,446027707920),(89,621670290693)]),
    (14,3029588,95981209,[(101,92951511)],[(97,3029697)]),
    (111,9990,10201,[],[(101,10200)])]),
  (130,13353756090997411579403749204440236542538872688049072000,[
    (2,29544164012376452023506052101,47170621393589488835748411168481,[(109,30618620670596931058100475290912),(107,23163004059285536399211945810918),(103,14961743895695035340964596435285),(101,13539415688700129723661537878768)],[(97,28185060418191104924495437090998),(89,10284517503690070347094748906447),(83,43048584221439558181209211934423),(79,24881539116759589368255691326172)]),
    (3,95674231083647228520,1097137931019320487159769,[(109,296054558273541072454694),(107,952053921274954060610735),(103,422143183563094186877762)],[(101,731783794006024565693076),(97,591304755893184630713911),(89,298073580047162945129128)]),
    (4,968098240469609911,138510027902956758889,[(109,58628644922478708901),(107,74499497932256766638)],[(103,103128542784942542979),(101,35316594704008482489),(97,5446775462227016770)]),
    (5,1607752638451,14721014762775721,[(109,9564137105787879),(107,11163232611618378)],[(103,7834371698617374),(101,880288109527810)]),
    (10,3673949637,1443095261521,[(109,744807688212)],[(107,890763753443),(103,1250619081386)]),
    (16,629573,136025569,[(109,67697937)],[(107,68327631)]),
    (130,11643,11881,[],[(109,11880)])]),
  (148,33312720618553145840562713089120360606823375590405920630576000,[
    (2,977623300621960174646818822345155,3877645924256961102659859555567316609,[(131,140093262224772209291364892748192780),(127,3859374420118854025729972437567247413),(113,478290573318561652180223885975293575),(109,532641877652332338990058984486647648)],[(107,2916108953432826892645767383477561010),(103,1288771753127537453857919200012287526),(101,1519356019925014560075625786060441573),(97,2256774267321832181758464334816306276),(89,2519172569906113096110041317125288634)]),
    (3,3066892203816278580417,5100372798115296729169081,[(131,1269074753682904086798670),(127,4344598045341066511380371),(113,4977746558862309330323838)],[(109,1050468162359071719238847),(107,1655427139295697671900804),(103,2003803734804840867864712)]),
    (4,518401786110870167,480759053456055870409,[(131,351611612372644789319),(127,459238312145666364647)],[(113,448078431762903979461),(109,9630557589642395182),(107,173718246497310082617)]),
    (6,15013223779815,41991357625649041,[(131,17974973085369026),(127,20825151568452271)],[(113,30645897228711991),(109,14536693368764793)]),
    (9,4653393784,3534328560361,[(131,2912355933341)],[(127,887690805259),(113,3268610382121)]),
    (17,9386935,276789769,[(131,250773692)],[(127,26016076)]),
    (148,16883,17161,[],[(131,17160)])]),
  (168,3203148300336176934962225892573533565278968596048507174063660957360528000,[
    (2,295286226821672697258089391163992088758,418878374994756825914581499204220551860369,[(149,160600546279688757361601627008978214379328),(139,273124049903418378596961737331130402791622),(137,156423812155056241293372141718918527784609),(131,312358636723262228379983651612167729279013),(127,213425660965150449213592334333206305114298)],[(113,217722278552760674570841679866740684681437),(109,175434626207719044335574239545509760631024),(107,29378926991072559281108301498907249816043),(103,135032900601571151345826065348141604992220),(101,2012061599327819279464218553181727971881)]),
    (3,431051265292401536926403910,338067317607548224195531030609,[(149,49839841922864075392638757857),(139,151475015192202524551561106153),(137,6340225680529435500923167072)],[(131,303632163993073875620635147997),(127,210859769057718093831424277260),(113,304204987024099702091522557890),(109,325917267559705189793419108206)]),
    (4,4015572083227167612176,28454449760756520848037289,[(149,16100391779407387725464818),(139,11979115695564077458616806),(137,23337833641487872658888914)],[(131,23185045801798172077274367),(127,12296330512274347467965770),(113,26919081612494226003938480)]),
    (5,119814633204270332,2228400795736276987081,[(149,196030212786493804593),(139,1461418481588653056431)],[(137,2020508537580050176682),(131,763922957946303683643),(127,14921401571053252812)]),
    (7,50983337303531,138161125657900489,[(149,117736603590911191),(139,88255505039584278)],[(137,40235958913425546),(131,30094183771879962)]),
    (11,10150519053,8050878483649,[(149,556646028215)],[(139,1775101823940),(137,5719130631493)]),
    (20,15340723,428945521,[(149,303687478)],[(139,125258042)]),
    (168,21885,22201,[],[(149,22200)])]),
  (181,233398525209048950364126761403658816544333459669051688264166752003070906265328000,[
    (2,45006093784514804777085360613349529197428524,140787642994928411314692410145303414168609912481,[(167,21913986096345664366491439364651372258092281189),(163,16993713390972013063578552423350071483259888943),(157,331278481630323658414222069391358595552735402),(151,4241967928490672276356023234499515176256962847),(149,128935379369077269440580428047128913872175881292)],[(139,125128378733446026556384145076090793856600042292),(137,129956093286117253238161117042324132903786388925),(131,22495176102330499611030044205956643648407923782),(127,64357820807341259633159348998779966065172105197),(113,38060846081799113153599984323094007808758823548),(109,10735931702163550261014335795946881006376616506)]),
    (3,2209016474938859264651747466,3352776641566189938362909709841,[(167,2822131724363236717095245632275),(163,1668627555851922524557670785247),(157,2477346787814719353620985619917)],[(151,241448149004503481373268617322),(149,3260352908192084797050441769549),(139,24467755626563468832315629061),(137,2916731685411729410921710785992)]),
    (4,10218869490182860496125,178633738694985877689962689,[(167,75920459849821349215071453),(163,9802702059441055729307298),(157,54099592655201816583048865)],[(151,113968027577560614129024483),(149,108543269897543330932732610),(139,173567164045389466480703357)]),
    (5,20152639177757248594,9245574178095640892809,[(167,5050273478041844216754),(163,2393430659676382929758)],[(157,3738139164221719223406),(151,7080258353744484260749),(149,229046700506851154950)]),
    (7,791740327838645,416448546376093009,[(167,1956138964296611),(163,100863652976407035)],[(157,97011949908374622),(151,216616804527014740)]),
    (11,56963616999,18264486047809,[(167,1838957181048)],[(163,7161020405737),(157,9264508461023)]),
    (22,21892677,740982841,[(167,578752527)],[(163,162230313)]),
    (181,27542,27889,[],[(167,27888)])]),
  (211,71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000,[
    (2,2035716689055097255090138743973436020203946798977,29154800456276941165752531186539568910258514458225441,[(181,11681142541103480655098065515537327356187334354222006),(179,4271172352353670666709602739915006911917651348800294),(173,21950119238240112108252924762815199514011664482180957),(167,1808519659699491133305313168371524766565571731246370),(163,5029035736802936556236360059765547981320891706953487),(157,20036606747913967436725541738000742315703648623568460)],[(151,9329126973772929377892656792991215068165699815236736),(149,16396866740105125327489126813888250863181289650259126),(139,11625101325767690841103333174323318611077666548634584),(137,12341354873734365046720862074540831956524263272982105),(131,27812670489465054706866423172008582403696878981155451),(127,3492285602425881972362445920540296802940011775887628)]),
    (3,12472523098043460305707309836638,290461987883083614462970612935887761,[(181,89219467783873215480018109275475063),(179,142896673480885334876558339992771723),(173,207959486663728012653698228941501652),(167,227326681111695150521110816757561123)],[(163,136796674860966738220300021817409897),(157,173753986422819095916933818318782305),(151,108574515272467069254326500331238603),(149,75320465935899840928936616308810677)]),
    (4,2429273187110369756979894548,13083283990950120015448430833561,[(181,4554249584347094675259421422604),(179,1045731728124067830578428618481),(173,687627575855008145420842049557)],[(167,4621768936815252694331024438748),(163,10940735583233458786677452529642),(157,7975023001502111778656849092225),(151,9424715562973366135421274349425)]),
    (5,29659030768166920684,23278959731243686961089,[(181,18145807351935839379913),(179,2422273079615694027286)],[(173,21843129611163635969403),(167,4977318544135899650363),(163,22448350606879991856301)]),
    (6,1911853659189694467,23278959731243686961089,[(181,18145807351935839379913),(179,2422273079615694027286)],[(173,21843129611163635969403),(167,4977318544135899650363),(163,22448350606879991856301)]),
    (9,63661920381524,876169962408961081,[(181,327430446255392403),(179,539303517325599402)],[(173,212448308236220073),(167,673157653000710283)]),
    (16,15733764903,31416327670729,[(181,9479271054765)],[(179,10836529865388),(173,11100526750575)]),
    (25,2915528,1049695201,[(181,523389735)],[(179,526305465)]),
    (211,32370,32761,[],[(181,32760)])]),
  (248,33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000,[
    (2,1951078618624155955045836500802447479840821047004911402,27006865001282233173915088750021665514478719240118910748801,[(211,2896560732713161505928540436678274361124769982066166501775),(199,19533790415184641923195118483545126772839422115469961884243),(197,14027786974563819122362863228192860765308614559569094871662),(193,21503841957449320886604945561945087854544399418580009500891),(191,23641463606149724963925834248840269954356456756481385235135),(181,3945387988649209974370672896358587685122406223351213541826)],[(179,20493052925195060552335993033278510460145473015355671702993),(173,8303557477423205241283258601279674097505201458370617685538),(167,17430656173512144470238143981512064945341064445557043762000),(163,19827464666152705795866902072261756465257326113055044339874),(157,17497652402550905261366544985104710059889859477654225512530),(151,15380208852315679038782835288760638862572087598480069122985),(149,4566630837116053481143968432394096317343953516841871580154)]),
    (3,3386911692807326224841188367953348114,81465406421724214604435156184132422026921,[(211,58762832412282999658741506383442164393714),(199,64670790679016795902114290168444507746277),(197,69603183440220863919551158462043929232102),(193,56154682683674486138781633605835970575404)],[(191,34320381329883486040831224894984545218929),(181,2797490376497657013827097790273464631125),(179,4197727474244457985453713768609051801331),(173,37764410728557644873598628651096034722226),(167,79055532984242681489276527195932441813496)]),
    (4,21352290154825158703498251449,97599609479061379209933367077841,[(211,1367942236583506673861737630704),(199,49749898157731698712954595788826),(197,77915718026238234705407394645718)],[(193,49686740437365860397808436196867),(191,33685389187545895826108687395551),(181,89970031631136218434723838886200),(179,88022718239644102088868777767497)]),
    (5,246930554050682832034883,3046084999814655572857693801,[(211,250071666726321648633114055),(199,1237940758743897042740630894),(197,2955900978974462853302603740)],[(193,2048005389013348926592608756),(191,1781259595434501448309344093),(181,865076610551434798994779864)]),
    (7,7805210151872322201,92978999414384651654641,[(211,51137301041320333784406),(199,18360540779790610740620)],[(197,5608591760392549911709),(193,49947912112589247486090),(191,60903653134676561386456)]),
    (9,1659725323009868,2548696565729685361,[(211,253146519926701302),(199,2279416839687085337)],[(197,1459315787242117509),(193,1105513984603466573)]),
    (15,167492231282,68423221179889,[(211,49024782291891)],[(199,34072521443080),(197,53749138624806)]),
    (29,36551502,1763076121,[(211,687671365)],[(199,1075404755)]),
    (248,44063,44521,[],[(211,44520)])]),
  (278,22758455867693502107120707756904220003315214360678005312879915227694429505545426681153113044812707729207780780605464288000,[
    (2,16966020616724512450576188139521882467304996971122241328686508642,1971729629767660482531501682985286183813963921698241905612800254867289,[(241,446381310614744368809192603942313803670215933031631390935120100398581),(239,1416534528750818144318993619941303358225059740808647486574683287389733),(233,364171986915955933215630558221618828217550815871875915702620202169027),(229,1298218581961018690353877502528860268773069664735548454777726725273312),(227,1718801514477935555024016070523706458319382200290386542688997936082279),(223,1064152738509405773103480336818397632918075523225062126822215327884799),(211,1915750063899276509801333489833887928241518325304931383192041971761513)],[(199,833383261610845714921650341400664633334464486285325446734856459836082),(197,935135034798720885399644927131005114774403358570894393432172987994726),(193,1660055650330038400834127742492457784385882105516351161156622427256921),(191,121121846997322637574438619324306524983610458828589131615862651000729),(181,1356876911666673959240337762672179634751253521403097089894709616494705),(179,628546126476916580898747173621663277721538887557374701910962260953606),(173,1276890764280690817348577153250052351053568402898704420949156154226262),(167,737816716850919889407965562179871871142117949257515598514653930216036)]),
    (3,2122106828653866948780679568899623712979148,61686803720360534582970070071201014849388793249,[(241,45120443560752683161245803048067917457457414707),(239,15341515968758280742383235857766523992059263614),(233,51779691015432768349867304484234932429896430370),(229,21533506777233842719930018548910314025913145234),(227,9864333921787164605633204164386973594654731440)],[(223,25553462901715840101533983057506503366192948600),(211,20004808340211706796992921805170599321566797622),(199,60481137548305307347111914109606368615873808123),(197,2185558893954900539864048193663876817694596375),(193,56569559673650178550287917086691064625634830159)]),
    (4,1183474467324284981580893062692026,42672216097660228386637311921274310089,[(241,41653919382532095666059509983930149455),(239,26555369577275050129721057524650091923),(233,35357518037190776280942846656867547583),(229,1118863048650537061299866590868827375)],[(227,35467568616637037815041810092884733389),(223,37523644910104448654090430392837264089),(211,37416903753744524960300698160030244542),(199,40939509259826899752367652125577002177)]),
    (5,13687212295358492041546430,24203274940537991885511625009,[(241,23210241002015892839985993522),(239,23061351200324237081998839354),(233,8337778333326116234280211662)],[(229,8704982144762439025812527589),(227,15061934396519082182706850107),(223,18436812685204200177262077801)]),
    (6,667351906082036230118144,24203274940537991885511625009,[(241,23210241002015892839985993522),(239,23061351200324237081998839354),(233,8337778333326116234280211662)],[(229,8704982144762439025812527589),(227,15061934396519082182706850107),(223,18436812685204200177262077801)]),
    (8,56247255599011302876,486703431408996599278321,[(241,327764983663013601421674),(239,369213303160214993433732)],[(233,61849858595492043294611),(229,291274012534847719756504),(227,410008136273421439928441)]),
    (13,1044555492583218,9445233391080684649,[(241,5939759122763416725),(239,8575136262111188971)],[(233,2470350695720212959),(229,1905220701566550642)]),
    (20,4938452927,180111618601489,[(241,38164523512483)],[(239,22100494297681),(233,119846600791324)]),
    (32,6911371,3317644801,[(241,1655366580)],[(239,1662278220)]),
    (278,57563,58081,[],[(241,58080)])]),
  (300,9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000,[
    (2,6205770594534300999704681245558919495296083104163648828650795404404,194359385136268856955157342868037635252197737756450732411520203115356649,[(277,163919567972190830993263850326166787687057305656211338552754439442726472),(271,54093841753044422545491157367447192502211595154502974775554158462955160),(269,75507953662204642096203524311525186249634233963175508762353421732409808),(263,146455861913392836290242100762263291170608195717792199164666895669671441),(257,63231759266728416755021589782561321235737482610041232086159459258168688),(251,90458975110961340671404003231323305040633356081564552559016450465047978),(241,48210872086538203924742202074685666759842509733943728617840112365195903)],[(239,19190611721933375697678391725910475356215669210034525495018888772441160),(233,45019603751930978213102167779210765777531112237973953472616304484805575),(229,60626815317386891212457119708536443573834415709464371022437548531893062),(227,26252039056617268808008987295727492118133405553860876352814543532435760),(223,55240916759155101132220512861647005502917067012199614951123621042700454),(211,3234884759685883583112948744754517816802823918544731536060206880089829),(199,88907357433991827068575926518383418666032726937655741461950164880550635),(197,31445865115582265784262231850045306803796789285288313247234800055691319)]),
    (3,225262595745828840558254467335225204405301288879,57120536077522705937499612195391654900519403828630329,[(277,14724381695021720610692239304730304608132170213693379),(271,5010423243302804586666473792060470865989651549734298),(269,17853473065122525119725110612390280107862624291982313),(263,38106232803151812846506124205122996193808893727946304),(257,1548028881266418017352636767093386156821900904680590)],[(251,31066731777214893715154112027985191586900166222568185),(241,46381116061225673365100793904148789393491771904100049),(239,15102877337210928166069512840934160185615527669750247),(233,19387039690626708534037610829307716723405672142539786),(229,13367083364988437429968826697847988957860722026371568),(227,25934756390958901358725007799945334822188514661154596)]),
    (4,5342403362034186781549525390419099,389365756060751641195473089061408475849,[(277,370803023121833767855627130430556617951),(271,55663063859177182784973951363076858811),(269,237506600333957749211964824671874472651),(263,14382592009935382082355299954486817155)],[(257,264961366135846769295095057623189834146),(251,180131336425559393252222324308880992954),(241,110251359724783001172513393755340365934),(239,323763682631913319127140374138227943793)]),
    (5,134404446331179656347728233307,6816508045390515593135153254694569,[(277,5434976725891135854198834936148058),(271,6275668563622967025425038495702926),(269,5827016461404915949814971806299553)],[(263,6576542206784696433261740335971134),(257,3698411517428189931650613211937116),(251,5111326115018703625899553577007129),(241,1158598636801969145425013910406928)]),
    (6,1836654503674007193412994,117362098541528479074657000649,[(277,55304531493516730543893093517),(271,82430410356192344979356999598),(269,105630916568492237326381077352)],[(263,39652911606579834260647603770),(257,97068187544499050021807485828),(251,89361436596833719166541742530)]),
    (8,189044203752792128234,1862860883819756497113649,[(277,1780435559619414080195654),(271,679108051939738575144997)],[(269,1115873260584670545838105),(263,54833592497463086471156),(257,95471302998226706577385)]),
    (11,6635602866698005,28204225405679972401,[(277,15626660460142410128),(271,6712621776199673719)],[(269,1286634348117764941),(263,4578308821220123612)]),
    (17,542010663292,407758177878529,[(277,143809303543261)],[(271,106651963329321),(269,157296911005946)]),
    (22,203945384,5635054489,[(277,2712983981)],[(271,2922070507)]),
    (34,5140566,5635054489,[(277,2712983981)],[(271,2922070507)]),
    (300,76153,76729,[],[(277,76728)])])
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 250000000 in
private theorem full : box 50 cases288 = true := by decide +kernel

end E288Window

theorem result : OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H1_R1.H2 := by

  intro b c d hb hb' hc hcd _ hu _ hch hs hn
  refine E288Window.box_sound hb hc hcd (by omega) hch ?_ _ _ hb' E288Window.full
  intro p hp hpb hbp
  obtain ⟨y,hy,_,h⟩ := hn p hp hbp hpb
  exact ⟨y,hy,h⟩

end Child1

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1.H1 :=
  OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H1_R1.main Child0.result Child1.result
