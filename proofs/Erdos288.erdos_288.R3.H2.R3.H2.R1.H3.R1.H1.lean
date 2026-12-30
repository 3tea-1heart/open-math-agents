import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos288.erdos_288.R3.H2.R3.H2.R1.H3.R1.H1.R1
-- Credit: @justinehler

/-
# Reduction `Erdos288.erdos_288.R3.H2.R3.H2.R1.H3.R1.H1.R1`

Substantive Sylvester-Schur LCM reduction for `50 ≤ b ≤ 300` in Erdős 288:

1. **Prime-power LCM bound**: from `∀ z ∈ Finset.Icc c d, ∀ p, p.Prime → p ^ padicValNat p z ≤ b`,
   picking for each prime `q` an element `z0 ∈ [c, d]` maximizing `padicValNat q z0` yields
   `(∏ z ∈ Finset.Icc c d, z) ∣ (d - c).factorial * Nat.lcmUpto b`,
   and cancelling `(d - c).factorial` gives
   `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`.
2. **Chebyshev cap on `[50, 300]`**: proves `Nat.lcmUpto b ≤ 3 ^ b` for all `50 ≤ b ≤ 300`
   via 18 prime-power factorization checkpoints covering `[49, 300]`.
3. **Sharp interval length bound**: combining `(1)` and `(2)` with `2 ^ L * L! ≤ L ^ L` (`L ≥ 6`)
   and `2 * b * (2 * b - 3) ≤ 9 * d` reduces `3 * (d - c) < 2 * b` to
   `5 * (d - c + 1) ≤ b` (more than 3x tighter).
4. **Structural split**: isolates the singleton divisor case `c = d` (`H1`, carrying
   `y ∣ Nat.lcmUpto b`) from the multi-element case `c < d` (`H2`, carrying both
   `5 * (d - c + 1) ≤ b` and `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`).
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1_H1_R1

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
-- Section 4: Length tightening 5 * (d - c + 1) ≤ b for 50 ≤ b ≤ 300
-- ============================================================================

private lemma len_bound_check_small :
    (List.range 75).all (fun i =>
      let b := i + 50
      let L0 := b / 5 + 1
      let dmin := (2 * b * (2 * b - 3) + 8) / 9
      decide (L0 ^ L0 * 3 ^ b < L0 * (2 * (dmin - L0)) ^ L0)) = true := by
  decide

private lemma len_le_fifth_b {b c d : ℕ} (hb50 : 50 ≤ b) (hb300 : b ≤ 300)
    (hc : 2 * b < c) (hcd : c ≤ d) (hlen : 3 * (d - c) < 2 * b)
    (hquad : 2 * b * (2 * b - 3) ≤ 9 * d)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    5 * (d - c + 1) ≤ b := by
  by_contra hbig
  push Not at hbig
  let L := d - c + 1
  let L0 := b / 5 + 1
  let dmin := (2 * b * (2 * b - 3) + 8) / 9
  have hL0_le_L : L0 ≤ L := by omega
  have hL0_ge11 : 11 ≤ L0 := by omega
  have hdmin_le_d : dmin ≤ d := by omega
  have h9dmin : 2 * b * (2 * b - 3) ≤ 9 * dmin := by omega
  have h2L_le_dmin : 2 * L ≤ dmin := by
    have h3L : 3 * L ≤ 2 * b + 3 := by omega
    zify [show 3 ≤ 2 * b by omega] at h9dmin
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
  by_cases h125 : b < 125
  · have hmem : b - 50 ∈ List.range 75 := List.mem_range.mpr (by omega)
    have hrow := List.all_eq_true.mp len_bound_check_small (b - 50) hmem
    have hb_eq : b - 50 + 50 = b := by omega
    simp only [hb_eq, decide_eq_true_eq] at hrow
    exact not_lt.mpr hpow_le hrow
  · have hge243 : 243 * L0 ≤ 2 * (dmin - L0) := by
      have h5L0 : 5 * L0 ≤ b + 5 := by omega
      have h9d : 2 * b * (2 * b - 3) ≤ 9 * dmin := h9dmin
      have hL0d : L0 ≤ dmin := by omega
      zify [show 3 ≤ 2 * b by omega, hL0d] at h9d ⊢
      nlinarith
    have hb_lt_5L0 : b < 5 * L0 := by omega
    have h3_le : 3 ^ b < 243 ^ L0 := by
      calc 3 ^ b < 3 ^ (5 * L0) := Nat.pow_lt_pow_right (by norm_num) hb_lt_5L0
        _ = (3 ^ 5) ^ L0 := by rw [pow_mul]
        _ = 243 ^ L0 := by norm_num
    have hgt : L0 ^ L0 * 3 ^ b < L0 * (2 * (dmin - L0)) ^ L0 := by
      have hL0_pos : 1 ≤ L0 := by omega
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

/-- Singleton case `c = d`: a single `b`-power-smooth integer `y ∣ Nat.lcmUpto b`
with `2 * b < y` and `2 * b * (2 * b - 3) ≤ 9 * y` misses `p ^ 2 ∣ p + y` for some
prime `p ∈ (2b/3, b]`. -/
def H1 : Prop :=
  ∀ b y : ℕ, b ≤ 300 → 50 ≤ b → 2 * b < y →
    2 * b * (2 * b - 3) ≤ 9 * y →
    y ∣ Nat.lcmUpto b →
    (∀ p : ℕ, p.Prime → p ^ padicValNat p y ≤ b) →
    ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p ∧ ¬ p ^ 2 ∣ p + y

/-- Multi-element case `c < d`: tightened from `3 * (d - c) < 2 * b` to
`5 * (d - c + 1) ≤ b`, and carrying the Sylvester-Schur binomial LCM inequality
`(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`. -/
def H2 : Prop :=
  ∀ b c d : ℕ, b ≤ 300 → 50 ≤ b → 2 * b < c → c < d →
    5 * (d - c + 1) ≤ b →
    2 * b * (2 * b - 3) ≤ 9 * d →
    (d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p ∧
      ∀ y ∈ Finset.Icc c d, ¬ p ^ 2 ∣ p + y

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1.H1 := by
  intro h1 h2 b c d hb300 hb50 hc hcd hlen hquad hsmooth
  by_cases heq : c = d
  · subst heq
    have hsm_c : ∀ p : ℕ, p.Prime → p ^ padicValNat p c ≤ b :=
      fun p hp => hsmooth c (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) p hp
    have hdvd : c ∣ Nat.lcmUpto b := single_dvd_lcmUpto (by omega) hsm_c
    obtain ⟨p, hp, hpb, htop, hmiss⟩ := h1 b c hb300 hb50 hc hquad hdvd hsm_c
    refine ⟨p, hp, hpb, htop, fun y hy => ?_⟩
    simp only [Finset.mem_Icc] at hy
    have : y = c := by omega
    rw [this]
    exact hmiss
  · have hlt : c < d := lt_of_le_of_ne hcd heq
    have h5 := len_le_fifth_b hb50 hb300 hc hcd hlen hquad hsmooth
    have hch := choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
    exact h2 b c d hb300 hb50 hc hlt h5 hquad hch hsmooth

end OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1_H1_R1

namespace Child0

-- Credit: @damred
-- Choose L divisible by all positive integers through b, and write L = yz.
-- For a product P of primes in (2b/3, b], the conditions on y fix y modulo
-- P², and multiplying by z fixes z modulo P. Compare the two quotients.

namespace SingletonDivisor

private def product : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * product ps

private def valid (lo hi L R S : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    decide (p.Prime ∧ 2*hi < 3*p ∧ p ≤ lo ∧
        p.Coprime (product ps) ∧ (p^2).Coprime ((product ps)^2) ∧
        p^2 ∣ p + R ∧ p^2 ∣ p*S + L) && valid lo hi L R S ps

private theorem combine {lo hi L R S y z : ℕ} (ps : List ℕ)
    (hz : L = y * z) (v : valid lo hi L R S ps = true)
    (hp : ∀ p : ℕ, p.Prime → 2*hi < 3*p → p ≤ lo → p^2 ∣ p + y) :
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

-- For y = R + P² i and z = S + P j, reducing yz modulo P³
-- eliminates the product ij. A multiplier c gives a lower bound for
-- a nonnegative linear combination of i and j.
private theorem weighted {P L R S i j : ℕ}
    (h : L = (R + P^2*i)*(S + P*j)) (c : ℕ) :
    c*(L-R*S) % P^3 ≤ (c*(S*P^2) % P^3)*i + (c*(R*P) % P^3)*j := by
  have hex : L = R*S + ((S*P^2)*i+(R*P)*j+P^3*(i*j)) := by rw [h]; ring
  have hd : L-R*S = (S*P^2)*i+(R*P)*j+P^3*(i*j) := by omega
  have hm : c*(L-R*S) ≡ (c*(S*P^2) % P^3)*i + (c*(R*P) % P^3)*j [MOD P^3] := by
    rw [hd, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc c (S*P^2),
      ← Nat.mul_assoc c (R*P)]
    have hs : c*(P^3*(i*j)) ≡ 0 [MOD P^3] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have h1 := (Nat.mod_modEq (c*(S*P^2)) (P^3)).symm.mul_right i
    have h2 := (Nat.mod_modEq (c*(R*P)) (P^3)).symm.mul_right j
    exact (h1.add h2).add hs |>.trans (by rw [Nat.add_zero])
  rw [show c*(L-R*S) % P^3 = _ from hm]
  exact Nat.mod_le _ _

-- A pair (u,c) rules out t ≤ i ≤ u. Indeed j ≤ K/t on this interval.
-- Each successful test raises the lower bound for i to u+1.
private def cuts (P L R S K d : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | t, [] => decide (K/d < t)
  | t, (u,c) :: cs =>
    decide ((c*(S*P^2) % P^3)*u + (c*(R*P) % P^3)*(K/t) < c*(L-R*S) % P^3) &&
      cuts P L R S K d (u+1) cs

private theorem cuts_sound {P L R S K i j d : ℕ}
    (h : L = (R + P^2*i)*(S + P*j)) (hd : 0 < d) (hj : d ≤ j)
    (hk : i*j ≤ K) (cs : List (ℕ × ℕ)) {t : ℕ} (ht : 0 < t) (hi : t ≤ i)
    (hc : cuts P L R S K d t cs = true) : False := by
  induction cs generalizing t with
  | nil =>
    rw [cuts] at hc
    have he : K/d < t := of_decide_eq_true hc
    have hm : i ≤ K/d := (Nat.le_div_iff_mul_le hd).mpr
      ((Nat.mul_le_mul_left i hj).trans hk)
    omega
  | cons a cs ih =>
    obtain ⟨u,c⟩ := a
    rw [cuts] at hc
    obtain ⟨hlt, hr⟩ := Bool.and_eq_true_iff.mp hc
    have hu : u+1 ≤ i := by
      apply Nat.le_of_not_gt
      intro hi'
      have hiu : i ≤ u := by omega
      have hj' : j ≤ K/t := (Nat.le_div_iff_mul_le ht).mpr (by
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_right j hi).trans hk)
      exact (Nat.not_le_of_lt (of_decide_eq_true hlt))
        ((weighted h c).trans (Nat.add_le_add (Nat.mul_le_mul_left _ hiu)
          (Nat.mul_le_mul_left _ hj')))
    exact ih (by omega) hu hr

private theorem quotient {L a r m d : ℕ} (ha : a ∣ L) (hr : a ≡ r [MOD m])
    (h : ∀ i : Fin d, ¬ (r % m + m*i.val) ∣ L) :
    d ≤ a/m ∧ a = r % m + m*(a/m) := by
  have he : a = r % m + m*(a/m) := by
    rw [← (show a % m = r % m from hr), Nat.mod_add_div]
  refine ⟨?_, he⟩
  apply Nat.le_of_not_gt
  intro ht
  apply h ⟨a/m, ht⟩
  change (r % m + m*(a/m)) ∣ L
  rw [← he]
  exact ha

private def cert (lo hi L R S d : ℕ) (ps : List ℕ) (cs : List (ℕ × ℕ)) : Prop :=
  valid lo hi L R S ps = true ∧
  (∀ i : Fin hi, i.val + 1 ∣ L) ∧
  (∀ i : Fin d, ¬ (R % (product ps)^2 + (product ps)^2*i.val) ∣ L) ∧
  (∀ i : Fin d, ¬ (S % product ps + product ps*i.val) ∣ L) ∧
  0 < product ps ∧ 0 < d ∧
  cuts (product ps) L (R % (product ps)^2) (S % product ps)
    (L/(product ps)^3) d d cs = true

private theorem band {lo hi L R S b y d : ℕ} {ps : List ℕ} {cs : List (ℕ × ℕ)}
    (hc : cert lo hi L R S d ps cs) (hy : y ∣ Nat.lcmUpto b)
    (hp : ∀ p : ℕ, p.Prime → 2*b < 3*p → p ≤ b → p^2 ∣ p + y)
    (hl : lo ≤ b) (hu : b ≤ hi) : False := by
  obtain ⟨v, hd, ht, ht', hP, hpos, hc'⟩ := hc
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
    hp p hpr (by omega) (by omega))
  obtain ⟨hi, hey⟩ := quotient (Nat.dvd_trans hy hL) my ht
  obtain ⟨hj, hez⟩ := quotient hzl mz ht'
  let P := product ps
  let i := y / P^2
  let j := z / P
  have h : L = (R % P^2 + P^2*i)*(S % P + P*j) := by
    exact hz.trans (congrArg₂ Nat.mul hey hez)
  have hk : i*j ≤ L/P^3 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos hP)).mpr
    calc
      i*j*P^3 = P^2*i*(P*j) := by ring
      _ ≤ (R % P^2 + P^2*i)*(S % P + P*j) :=
        Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)
      _ = L := h.symm
  exact cuts_sound h hpos hj hk cs hpos hi hc'

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block50 : cert 50 55
    164249358725037825439200
    5753062265358
    2832166 1
    [37, 41, 43, 47]
    [(140, 2751178),
     (5699, 606924)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block56 : cert 56 58
    164249358725037825439200
    11554786061603
    1506390 1
    [41, 43, 47, 53]
    [(376, 3681979),
     (1939, 1814785)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block59 : cert 59 61
    591133442051411133755680800
    7186110617349911
    2222488 1
    [41, 43, 47, 53, 59]
    [(33, 29277718)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block62 : cert 62 66
    1182266884102822267511361600
    44583191208403
    4004069 100
    [47, 53, 59, 61]
    [(19883, 787745)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block67 : cert 67 70
    79211881234889091923261227200
    42803114622369095
    366888822 1
    [47, 53, 59, 61, 67]
    [(365, 64900589)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block71 : cert 71 78
    410555180440430163438262940577600
    541611873181461749
    808076656 1
    [53, 59, 61, 67, 71]
    [(272, 893351351),
     (509741, 769453726),
     (549539, 817175903)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block79 : cert 79 88
    8076030954443701744994070304101969600
    6890593202935106545005
    33140329158 1
    [59, 61, 67, 71, 73, 79]
    [(8390, 34863678916)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block89 : cert 89 100
    69720375229712477164533808935312303556800
    2885376113421600140629
    15248178265 1
    [67, 71, 73, 79, 83, 89]
    [(8331, 25676916036),
     (3136158, 153639983755),
     (8377339, 43920305454)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block101 : cert 101 106
    725301063514698899942645214354053893901390400
    35632752946241690900518776
    11622328625677 1
    [71, 73, 79, 83, 89, 97, 101]
    [(27874, 9719933433199)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block107 : cert 107 118
    955888052326228459513511038256280353796626534577600
    1079902085131470397882843006
    54639076658210 1
    [79, 83, 89, 97, 101, 103, 107]
    [(9748, 13969325562342),
     (1938280, 60502180732407),
     (3821018418, 42384952295592)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block119 : cert 119 126
    52573842877942565273243107104095419458814459401768000
    12068208771796292944748631898
    5184484070845 1
    [89, 97, 101, 103, 107, 109, 113]
    [(19, 66398559708443),
     (14445, 14385393260221),
     (15029890, 66284591886811),
     (25593488773, 46248992851177),
     (31706079726, 8193651070838)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block127 : cert 127 133
    1749342047920660916901891145781670987072592322134428432000
    214887543560078113516674668588916
    2186874250468871 1
    [89, 97, 101, 103, 107, 109, 113, 127]
    [(4143588, 2010268859310681),
     (515034589, 6135274314430369)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block134 : cert 134 145
    33312720618553145840562713089120360606823375590405920630576000
    333614031617447445156672201406534
    1997339348065505 1
    [97, 101, 103, 107, 109, 113, 127, 131]
    [(3955, 20018722582964463),
     (1897969, 17206572512359672),
     (1748853864, 5312830058106788),
     (529640175636, 12196574196437353),
     (3075586154374, 4603696193301098)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block146 : cert 146 151
    749502901196827228266820481792118993292919127408542808267329424000
    11219943272218679229922352469924445599
    1879765478415123656 1
    [101, 103, 107, 109, 113, 127, 131, 137, 139]
    [(100106059, 3606986159990760492),
     (9145347525, 3588885069422376647)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block152 : cert 152 160
    117671955487901874837890815641362681946988303003141220897970719568000
    32299380683589901229146139498518704886
    9005730834669256716 1
    [107, 109, 113, 127, 131, 137, 139, 149, 151]
    [(85797249, 5665574538086522376),
     (141933860086, 2445917643953968885)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block161 : cert 161 163
    19180528744528005598576202949542117157359093389512019006369227289584000
    76691324365194644187008322642044848917
    6556881216982815023 1
    [109, 113, 127, 131, 137, 139, 149, 151, 157]
    [(5648, 1547474165409797309),
     (482333626, 2504166076663972028),
     (7323623244169, 5016608417066548487)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block164 : cert 164 169
    41640927904370300154508936603455936348626591748630593262827592445686864000
    217117273646323392300002217929135805858
    7023069417691174743 1
    [113, 127, 131, 137, 139, 149, 151, 157, 163]
    [(461, 20245965199584169600),
     (11034403, 5225478827128520333),
     (9130291025, 3840274133411855734),
     (7685326511236, 8521929145834031739),
     (2339222527437308, 14856264760890856462),
     (4754474237285180, 18265785218827968962)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block170 : cert 170 172
    41640927904370300154508936603455936348626591748630593262827592445686864000
    97991772760053844798351151918092177478
    3192351692051227944 1
    [127, 131, 137, 139, 149, 151, 157, 163, 167]
    [(2327, 20941554494831018767),
     (6191326, 13409366532032490230),
     (64664406822, 12674718543592507615),
     (439725602795932, 18202604006676817710),
     (1472951392969965, 16908274333647644359)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block173 : cert 173 190
    233398525209048950364126761403658816544333459669051688264166752003070906265328000
    1246421159240263183453003115653543872844525
    1222234549571325648371 1
    [127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
    [(545040, 589815360462220832722),
     (180369574471, 4550061557723591521750),
     (1594512084628083, 1723211359148835921640)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block191 : cert 191 205
    337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000
    1237373172456955456253927135671351987773593148540
    547940032069300718226004 1
    [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191]
    [(3105779, 1401746664413265321785960),
     (47751623927078, 664278317254050846990966),
     (44778333281239814, 1123225609418792920304068)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block206 : cert 206 226
    15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000
    11886236801725238144897678523269548512868975428754
    3208219800661113813783565 1
    [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
    [(4022, 2362103734178460363869713),
     (32134002, 3782576958631693498848339),
     (3601036149450, 1166128093177550926426831),
     (6372388741849203, 3853609252323709247978343),
     (111119509454810257669, 2398391216612982378880716)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block227 : cert 227 244
    33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000
    5048613624849332058089580010422552034762030033405743934
    1576760553767290839840479084 1
    [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227]
    [(116, 1907012921907868446355732297),
     (17586, 1983499241710789755709112273),
     (1320338, 119777937291670174682640459),
     (51323287, 630152313087458497431256798),
     (3737726982, 30380417752044513217864399),
     (1538777179224, 1112392979166425862761229284),
     (57332315940025, 840813377156626896063109349),
     (30525158711387003, 1418419492952220423174695576),
     (25805923348276738963, 28770943966361837794825021),
     (144491127213604842353, 971683198946870339480961947),
     (8499978324613357617194, 1408719307071310860833924165),
     (2542927900378354762385970, 930650454513701116657892244)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block245 : cert 245 268
    1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000
    537563178698054461042579360433479850766212559968899956853555
    696407369222856801392898602475 1
    [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]
    [(341815, 1207929581987550260500094180968),
     (154791146495, 463009148265092611844840428565),
     (3676978612196400, 808034830521084939808453933958),
     (10644060111022557860594, 189735197734005001770304243274),
     (310426030249076090117064, 1067766900007076828315902172205)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block269 : cert 269 289
    30766951661432036257097520730189002884501808457271349280434541477083049998681312421410763147264896264746435967273501721768608000
    1076772362211420826022683379573501339196560598689065919205563817957
    594637040251695986020211663593027 1
    [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]
    [(30512, 684909896745086788505337156218991),
     (2151855306, 714595831071583805999056692640555),
     (82047699587501, 841319941743413099726758265505145),
     (1693935039778417150, 1071652820771303029451804089645076),
     (25169881621708451159104, 1007269330170448757298778649186222),
     (68651572814721519601657314, 856272357996608568173497704503737),
     (21127662333191288373345478478, 38010335332096947946052752898428)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block290 : cert 290 300
    9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000
    463111273944530541166118483084575942788935311823387035308833897007048481
    355613275840423455710846641584914108 1
    [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]
    [(22263205516252, 516519459386962029569935767537059467),
     (12604437126468576887806, 877263223482263912742444673349244079)] := by
  unfold cert
  decide +kernel

end SingletonDivisor

open SingletonDivisor

set_option maxHeartbeats 1500000 in
theorem result : OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1_H1_R1.H1 := by
  intro b y htop hbot _ _ hy _
  apply Classical.byContradiction
  intro hn
  have hp (p : ℕ) (hpr : p.Prime) (hh : 2*b < 3*p) (hl : p ≤ b) : p^2 ∣ p+y :=
    Classical.byContradiction fun h => hn ⟨p,hpr,hl,hh,h⟩
  by_cases hu50 : b ≤ 55
  · exact band block50 hy hp (by omega) hu50
  by_cases hu56 : b ≤ 58
  · exact band block56 hy hp (by omega) hu56
  by_cases hu59 : b ≤ 61
  · exact band block59 hy hp (by omega) hu59
  by_cases hu62 : b ≤ 66
  · exact band block62 hy hp (by omega) hu62
  by_cases hu67 : b ≤ 70
  · exact band block67 hy hp (by omega) hu67
  by_cases hu71 : b ≤ 78
  · exact band block71 hy hp (by omega) hu71
  by_cases hu79 : b ≤ 88
  · exact band block79 hy hp (by omega) hu79
  by_cases hu89 : b ≤ 100
  · exact band block89 hy hp (by omega) hu89
  by_cases hu101 : b ≤ 106
  · exact band block101 hy hp (by omega) hu101
  by_cases hu107 : b ≤ 118
  · exact band block107 hy hp (by omega) hu107
  by_cases hu119 : b ≤ 126
  · exact band block119 hy hp (by omega) hu119
  by_cases hu127 : b ≤ 133
  · exact band block127 hy hp (by omega) hu127
  by_cases hu134 : b ≤ 145
  · exact band block134 hy hp (by omega) hu134
  by_cases hu146 : b ≤ 151
  · exact band block146 hy hp (by omega) hu146
  by_cases hu152 : b ≤ 160
  · exact band block152 hy hp (by omega) hu152
  by_cases hu161 : b ≤ 163
  · exact band block161 hy hp (by omega) hu161
  by_cases hu164 : b ≤ 169
  · exact band block164 hy hp (by omega) hu164
  by_cases hu170 : b ≤ 172
  · exact band block170 hy hp (by omega) hu170
  by_cases hu173 : b ≤ 190
  · exact band block173 hy hp (by omega) hu173
  by_cases hu191 : b ≤ 205
  · exact band block191 hy hp (by omega) hu191
  by_cases hu206 : b ≤ 226
  · exact band block206 hy hp (by omega) hu206
  by_cases hu227 : b ≤ 244
  · exact band block227 hy hp (by omega) hu227
  by_cases hu245 : b ≤ 268
  · exact band block245 hy hp (by omega) hu245
  by_cases hu269 : b ≤ 289
  · exact band block269 hy hp (by omega) hu269
  exact band block290 hy hp (by omega) htop

end Child0

namespace Child1

-- Credit: @mjkang-estrella
-- Erdős & Graham, problem 288, https://www.erdosproblems.com/288
-- Formal Conjectures and reductions by @MBimrose and @justinehler
-- https://lefttosolve.com/p/Erdos288.erdos_288.R3.H2.R3.H2.R1.H3.R1.H1.R1.H2
-- Related singleton CRT calculation by @damred at
-- https://lefttosolve.com/p/Erdos288.erdos_288.R3.H2.R3.H2.R1.H3.R1.H1.R1.H1
--
-- Write L for the window length, M for a common multiple of 1,...,b.
-- On a cell i < L ≤ u, the binomial bound gives c^(i+1) ≤ i! M.
-- Each selected p would give an offset j < u with c+j = -p mod p².
-- Choose weights w with P dividing each w p² and sum w = -1 mod P.
-- Then c = sum w(p+j) mod P. Split this sum into two parts X,Y.
-- In the sorted merge of X residues (also shifted by P) with P minus
-- Y residues, check every point misses all half-open intervals of length B.
-- On short windows the narrower prime band requires a second test.
-- When the second list is empty, enumerate the offsets and additionally
-- use that the surviving short residues must divide M. See also our work on
-- https://lefttosolve.com/p/Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H1.R1.H2
-- All interval covers, weights and residue computations are checked below.

namespace E288Window

private def shifts (u : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range u).all f

private def walk (P M B u : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], t => (B ≤ t % P : Bool) || (M % (t % P) != 0)
  | (p,w) :: ps, t => shifts u fun j => walk P M B u ps (t + w * (p+j))

private def total : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,w) :: ps => w + total ps

private def legal (lo hi P : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,w) :: ps => decide (p.Prime ∧ p ≤ lo ∧ 2*hi < 3*p ∧ P ∣ w * p^2) && legal lo hi P ps

private abbrev Piece := List (ℕ × ℕ)
private abbrev Event := ℕ × Bool

private def sums (u : ℕ) : Piece → List ℕ
  | [] => [0]
  | (p,w) :: ps => (List.range u).flatMap fun j =>
      (sums u ps).map fun x => w * (p+j) + x

private lemma produce {lo hi P c u : ℕ}
    (hits : ∀ p : ℕ, p.Prime → p ≤ lo → 2*hi < 3*p → ∃ j < u, p^2 ∣ p + (c+j))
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
    (hits : ∀ p : ℕ, p.Prime → p ≤ lo → 2*hi < 3*p → ∃ j < u, p^2 ∣ p + (c+j))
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

private lemma direct {lo hi P M B c u : ℕ} (hc : c ∣ M)
    (hB : c < B) (hP : B ≤ P)
    (hits : ∀ p : ℕ, p.Prime → p ≤ lo → 2*hi < 3*p → ∃ j < u, p^2 ∣ p + (c+j))
    (ps : List (ℕ × ℕ)) (t : ℕ) (val : legal lo hi P ps = true)
    (cong : t ≡ (total ps + 1) * c [MOD P]) (ok : walk P M B u ps t = true) : False := by
  induction ps generalizing t with
  | nil =>
    simp only [total, zero_add, one_mul] at cong
    have ht : t % P = c := (show t % P = c % P from cong).trans (Nat.mod_eq_of_lt (hB.trans_le hP))
    simp [walk, ht, Nat.mod_eq_zero_of_dvd hc, hB.not_ge] at ok
  | cons x ps ih =>
    obtain ⟨p,w⟩ := x
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at val
    obtain ⟨⟨hp,hl,hh,hw⟩,vs⟩ := val
    obtain ⟨j,hj,hd⟩ := hits p hp hl hh
    simp only [walk, shifts, List.all_eq_true, List.mem_range] at ok
    refine ih (t + w * (p+j)) vs ?_ (ok j hj)
    have div : P ∣ w * (p+(c+j)) := hw.trans (Nat.mul_dvd_mul_left _ hd)
    have h0 : w * (p+(c+j)) ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr div
    refine (cong.add_right (w * (p+j))).trans ?_
    rw [total, show (w + total ps + 1)*c + w*(p+j) =
         (total ps + 1)*c + w*(p+(c+j)) by ring]
    simpa using h0.add_left ((total ps + 1)*c)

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
  legal lo hi P ps.1 && legal lo hi P ps.2 &&
    (if ps.2.isEmpty then walk P M B u ps.1 0 else apart B P u ps.1 ps.2)

private lemma cell_sound {lo hi M c d : ℕ}
    (hM : c ∣ M) (hr : 2*(d-c+1) ≤ d)
    (hlcm : (d-c+1)*d.choose (d-c+1) ≤ M)
    (hits : ∀ p : ℕ, p.Prime → p ≤ lo → 2*hi < 3*p → ∃ y ∈ Finset.Icc c d, p^2 ∣ p + y)
    (i u B P : ℕ) (ps : Piece × Piece)
    (ok : cell lo hi M i u B P ps = true) (hl : i ≤ d-c) (hh : d-c < u) (hcd : c ≤ d) : False := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ht,hP,hw⟩,vx⟩,vy⟩,wk⟩ := ok
  have hB : c < B := by
    have hc := height (c:=c) hr (by omega) hlcm hl
    exact lt_of_not_ge fun h => (hc.trans_lt ht).not_ge (Nat.pow_le_pow_left h _)
  have hhits : ∀ p : ℕ, p.Prime → p ≤ lo → 2*hi < 3*p → ∃ j < u, p^2 ∣ p + (c+j) := by
    intro p hp hpl hph
    obtain ⟨y,hy,hd⟩ := hits p hp hpl hph
    simp only [Finset.mem_Icc] at hy
    exact ⟨y-c, by omega, by rwa [Nat.add_sub_of_le hy.1]⟩
  split at wk
  · rename_i e
    have hz : ps.2 = [] := List.isEmpty_iff.mp e
    rw [hz, total, add_zero] at hw
    exact direct hM hB hP hhits ps.1 0 vx
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hw c)).symm wk
  · exact blocked hB hP hhits ps.1 ps.2 vx vy hw wk

private def multiple (hi M : ℕ) : Bool :=
  decide (0 < M) && (List.range hi).all fun i => M % (i+1) == 0

private lemma bounded {b c hi M : ℕ} (hb : b ≤ hi) (hc : 0 < c)
    (hs : ∀ p : ℕ, p.Prime → p ^ padicValNat p c ≤ b) (ok : multiple hi M = true) :
    c ∣ M ∧ Nat.lcmUpto b ≤ M := by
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
  refine ⟨dvd_trans ?_ hd, Nat.le_of_dvd ok.1 hd⟩
  rw [← Nat.factorization_prime_le_iff_dvd hc.ne' (Nat.lcmUpto_ne_zero b)]
  intro p hp
  rw [Nat.factorization_lcmUpto _ hp, Nat.factorization_def _ hp]
  exact Nat.le_log_of_pow_le hp.one_lt (hs p hp)

private abbrev Row := ℕ × ℕ × ℕ × Piece × Piece

private def stripe (lo hi M : ℕ) : ℕ → List Row → Bool
  | i, [] => decide (hi / 5 ≤ i)
  | i, (u,B,P,ps) :: tail => cell lo hi M i u B P ps && stripe lo hi M u tail

private theorem region {b c d : ℕ} (hc : 2*b < c) (hc' : c < d) (hu : 5*(d-c+1) ≤ b)
    (hch : (d-c+1)*d.choose (d-c+1) ≤ Nat.lcmUpto b)
    (hs : ∀ p : ℕ, p.Prime → p ^ padicValNat p c ≤ b)
    (hits : ∀ p : ℕ, p.Prime → p ≤ b → 2*b < 3*p → ∃ y ∈ Finset.Icc c d, p^2 ∣ p + y)
    (lo hi M : ℕ) (rs : List Row)
    (ok : (multiple hi M && stripe lo hi M 1 rs) = true)
    (hl : lo ≤ b) (hh : b ≤ hi) : False := by
  obtain ⟨om,os⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hm,hm'⟩ := bounded hh (by omega : 0 < c) hs om
  have ht : ∀ p : ℕ, p.Prime → p ≤ lo → 2*hi < 3*p → ∃ y ∈ Finset.Icc c d, p^2 ∣ p + y := by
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
    · exact cell_sound hm (by omega) (hch.trans hm') ht i u B P ps h2.1 h1 h hc'.le
    · exact ih u h h2.2

private def box : ℕ → List (ℕ × ℕ × List Row) → Bool
  | lo, [] => decide (300 < lo)
  | lo, (hi,M,rs) :: tail =>
    (multiple hi M && stripe lo hi M 1 rs) && box (hi+1) tail

private theorem box_sound {b c d : ℕ} (hb : b ≤ 300) (hc : 2*b < c) (hc' : c < d)
    (hu : 5*(d-c+1) ≤ b) (hch : (d-c+1)*d.choose (d-c+1) ≤ Nat.lcmUpto b)
    (hs : ∀ p : ℕ, p.Prime → p ^ padicValNat p c ≤ b)
    (hits : ∀ p : ℕ, p.Prime → p ≤ b → 2*b < 3*p → ∃ y ∈ Finset.Icc c d, p^2 ∣ p + y)
    (rs : List (ℕ × ℕ × List Row)) (lo : ℕ) (hl : lo ≤ b) (ok : box lo rs = true) : False := by
  induction rs generalizing lo with
  | nil => simp only [box, decide_eq_true_eq] at ok; omega
  | cons row rs ih =>
    obtain ⟨hi,M,rows⟩ := row
    rw [box, Bool.and_eq_true] at ok
    rcases le_or_gt b hi with hh|hh
    · exact region hc hc' hu hch hs hits lo hi M rows ok.1 hl hh
    · exact ih _ hh ok.2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 25000000 in
private def cases288 : List (ℕ × ℕ × List Row) := [
  (55,164249358725037825439200,[
    (3,9399479144449,9399479144449,[(47,7063438379260),(43,6400186177859),(41,27957998645),(37,5307375733133)],[]),
    (4,31007684,6865945321,[(47,5246589272)],[(43,1125138687),(41,494217361)]),
    (8,249565,4084441,[(47,2167028)],[(43,1917412)]),
    (11,2152,2209,[],[(47,2208)])]),
  (60,9690712164777231700912800,[
    (2,19286440406689,19286440406689,[(53,7380891220075),(47,18282393033774),(43,3077068642495),(41,9832527917033)],[]),
    (3,993267965,11473194769,[(53,3626983608)],[(47,5593766757),(43,2252444403)]),
    (4,190051268,11473194769,[(53,3626983608)],[(47,5593766757),(43,2252444403)]),
    (8,227473,6205081,[(53,3216304)],[(47,2988776)]),
    (12,2745,2809,[],[(53,2808)])]),
  (66,1182266884102822267511361600,[
    (2,80373179381881,80373179381881,[(61,11663938958940),(59,79565060657846),(53,62204091127166),(47,7313268019809)],[]),
    (3,2422065815,36384418009,[(61,20925196060)],[(59,28722890172),(53,23120749785)]),
    (5,226512089,36384418009,[(61,20925196060)],[(59,28722890172),(53,23120749785)]),
    (8,107845,12952801,[(61,6422445)],[(59,6530355)]),
    (13,3648,3721,[],[(61,3720)])]),
  (70,79211881234889091923261227200,[
    (2,360795202245263809,360795202245263809,[(67,326475854649200622),(61,332676253400564399),(59,72656546042496389),(53,162094533724999262),(47,188482418918530754)],[]),
    (4,6210921973,58145123689,[(67,55774761106)],[(61,32971300990),(59,27544185281)]),
    (5,3088365,16703569,[(67,1544215)],[(61,15159353)]),
    (9,282732,16703569,[(67,1544215)],[(61,15159353)]),
    (14,4409,4489,[],[(67,4488)])]),
  (79,32433859254793982911622772305630400,[
    (2,823344777962143441,823344777962143441,[(71,697580945581494671),(67,180295815713251727),(61,298050367082775387),(59,472814194526378839),(53,821293010982529698)],[]),
    (3,1058250264085,293109568516249,[(71,273282081338300),(67,33431075758592)],[(61,251045470266403),(59,28460509669202)]),
    (4,862691461,84202691329,[(71,44347975695)],[(67,2607300979),(61,37247414654)]),
    (6,141349564,84202691329,[(71,44347975695)],[(67,2607300979),(61,37247414654)]),
    (11,614921,22629049,[(71,17668704)],[(67,4960344)]),
    (15,4956,5041,[],[(71,5040)])]),
  (88,8076030954443701744994070304101969600,[
    (2,9748322738378710437961,9748322738378710437961,[(79,2519475176575045655573),(73,5425694359547993086694),(71,5147795106043270618102),(67,4927365625614010689181),(61,6654324040710003900140),(59,4570313906645807364192)],[]),
    (4,4875763082370,752603451437161,[(79,406871341956254),(73,721533314579181)],[(71,292471763809839),(67,84330482529047)]),
    (5,2189467537,167655034849,[(79,140227412580)],[(73,113699623934),(71,81383033183)]),
    (6,4886619,33258289,[(79,10466156)],[(73,22792132)]),
    (11,1166978,33258289,[(79,10466156)],[(73,22792132)]),
    (17,6146,6241,[],[(79,6240)])]),
  (100,69720375229712477164533808935312303556800,[
    (2,41067891286625719463809,41067891286625719463809,[(89,20811326300279716945806),(83,21049604316021979304211),(79,29025872210431989834139),(73,21793956944750897850188),(71,10835210357312479049170),(67,19687703731080095407912)],[]),
    (3,201761777186741109,9148561213327181881,[(89,7498101173705348412),(83,7913525369460977911)],[(79,6636041758168907607),(73,2084134605550609646),(71,3313880733095702066)]),
    (4,1270541762637,1814830631487241,[(89,1035835031555841),(83,863816176607151)],[(79,1020969451554511),(73,709040603256978)]),
    (6,4773622240,340557446329,[(89,199837269352)],[(83,162492716807),(79,318784906498)]),
    (12,1956387,54567769,[(89,10099274)],[(83,44468494)]),
    (20,7813,7921,[],[(89,7920)])]),
  (106,725301063514698899942645214354053893901390400,[
    (2,174189638140378859254369,174189638140378859254369,[(101,34151482823326901138000),(97,120112910219447129221208),(89,31227027668140131314380),(83,148424034821312803574270),(79,120043203595861155848909),(73,68610255293048456666339)],[]),
    (3,67162917116684110,32687115432610031761,[(101,26134311682027979516),(97,20448120037872531294)],[(89,10832429997550982625),(83,24530757263259379330),(79,16115727317119222517)]),
    (4,3518361970330,5237480441052721,[(101,4521761615954447),(97,996396002708510)],[(89,1320445453955597),(83,3636357809486887)]),
    (5,4031210677,760267156489,[(101,452836314364)],[(97,446027707920),(89,621670290693)]),
    (7,1028525919,760267156489,[(101,452836314364)],[(97,446027707920),(89,621670290693)]),
    (13,3029589,95981209,[(101,92951511)],[(97,3029697)]),
    (21,10080,10201,[],[(101,10200)])]),
  (118,955888052326228459513511038256280353796626534577600,[
    (2,3970256829693585458778588601,3970256829693585458778588601,[(107,525714853158832697659912684),(103,1816161409605332286874586717),(101,839899445003309226550749358),(97,207184196341752626236612499),(89,1552314783684008858204429857),(83,3059673901704637131754322381),(79,3909821899582883549055152306)],[]),
    (3,272034848618836540020,636157159060020102351961,[(107,249039775256093117192898),(103,568877648034914762090023),(101,171995044082691446160838)],[(97,433119647246092972225174),(89,91315577559808465645017),(83,394123785000459543741932)]),
    (5,96202253724226,11658111935271169,[(107,4162665873996728),(103,884605533782005)],[(101,4173652072111588),(97,2437188455380847)]),
    (8,1407952113,1239038360641,[(107,736020603609)],[(103,1171182644972),(101,570873472700)]),
    (15,3903995,121462441,[(107,79673590)],[(103,41788850)]),
    (23,11320,11449,[],[(107,11448)])]),
  (130,13353756090997411579403749204440236542538872688049072000,[
    (2,14009354241185703300543090361,14009354241185703300543090361,[(113,12041088792937042346578464775),(109,9249168813051145247829307364),(107,2821693674571947926548376834),(103,10263050349938286931079356988),(101,723745680335738225603980847),(97,9679542132208338522354196029),(89,11259127521700314002178678606)],[]),
    (3,1169483962750371306259,1768634546292854854253641,[(113,224801775286498819676847),(109,978770485807214937018575),(107,721573234844434013819439)],[(103,1432712347143066699731906),(101,374150901960590214241678),(97,1573894893836759878272477)]),
    (4,173163443279720977,187972637505883181449,[(113,174473466968417845292),(109,184934951587094395081)],[(107,134252096854363418177),(103,172876710730973909077),(101,85353323882683158168)]),
    (5,55315612527765,18426883394361649,[(113,7734990601752560),(109,2749841280885717)],[(107,12251326438805212),(103,14117608467279808)]),
    (7,7277052981,1736910490561,[(113,528187284427)],[(109,311974327654),(107,896748878479)]),
    (8,23405457,151708489,[(113,90034218)],[(109,61674270)]),
    (16,4954253,151708489,[(113,90034218)],[(109,61674270)]),
    (26,12631,12769,[],[(113,12768)])]),
  (145,33312720618553145840562713089120360606823375590405920630576000,[
    (2,489539947513819101459393959798929,489539947513819101459393959798929,[(131,84837235819946273978220245699086),(127,331013867418048925569852472290106),(113,10044597560390054395987251739942),(109,22414757297156602238356225412896),(107,409026040520324353616958915139886),(103,302611271165578816794297821506398),(101,313562789633888247126328804364886),(97,484649230639943132117574103042515)],[]),
    (3,3066892203816278580417,5100372798115296729169081,[(131,1269074753682904086798670),(127,4344598045341066511380371),(113,4977746558862309330323838)],[(109,1050468162359071719238847),(107,1655427139295697671900804),(103,2003803734804840867864712)]),
    (4,518401786110870167,480759053456055870409,[(131,351611612372644789319),(127,459238312145666364647)],[(113,448078431762903979461),(109,9630557589642395182),(107,173718246497310082617)]),
    (6,15013223779815,41991357625649041,[(131,17974973085369026),(127,20825151568452271)],[(113,30645897228711991),(109,14536693368764793)]),
    (9,4653393784,3534328560361,[(131,2912355933341)],[(127,887690805259),(113,3268610382121)]),
    (17,9386935,276789769,[(131,250773692)],[(127,26016076)]),
    (29,17002,17161,[],[(131,17160)])]),
  (154,749502901196827228266820481792118993292919127408542808267329424000,[
    (2,1849578019861046229269152752984769,1849578019861046229269152752984769,[(139,594859366255190790780938626729846),(137,1455597897137168408148258048608771),(131,1212502343886531675268222625201250),(127,1204077699084939265132748707690500),(113,962522197664394407823127891266645),(109,1814239730953676690169405452679446),(107,375925238205664649795555808908687),(103,1628165626117665259227506603838699)],[]),
    (3,15082940490644276844822,15227571623239864159070809,[(139,6360255835595761283769030),(137,5555885261652010749710528),(131,9613397294224152922287346)],[(127,3584790715694820770785037),(113,3788706636935785765006497),(109,1552107502377196826583179)]),
    (4,5127658993720275949,1281674238131458981489,[(139,588265987461817620612),(137,1109113590267523937202)],[(131,840508238210561119846),(127,1229545879261458541793),(113,77589019193015725013)]),
    (6,293889157268768,100373892875828881,[(139,74975209460377952),(137,82447882490631033)],[(131,77633161245899233),(127,66065425430578424)]),
    (12,16319269972,6223193804689,[(139,4393695289569)],[(137,3010966111161),(131,5041726208647)]),
    (19,656760,362635849,[(139,361978934)],[(137,656914)]),
    (30,19153,19321,[],[(139,19320)])]),
  (160,117671955487901874837890815641362681946988303003141220897970719568000,[
    (2,88252016532504376128592487378057097241,88252016532504376128592487378057097241,[(151,58839838398628635845220077765063988082),(149,77880884100032689388378181735547707272),(139,40433044373776136716024051460615983892),(137,31903134539562160585673185937456305865),(131,76737753668086376119739939202573743082),(127,65358691641190698298470907169129643905),(113,29615466429773768635838265205965593365),(109,77919674558199722716011715562311164890),(107,70823611485776068466198600229678453092)],[]),
    (3,160413293588676369834631,50809766543582851582433881,[(151,39273335624056145620315544),(149,37860725549772132504310783),(139,39270340240946261719397813)],[(137,11781347114799540203886848),(131,34569945467214811204271196),(127,40483372177542515077553339)]),
    (4,9188543306007386396,3150211826125789049689,[(151,2794999572059326892470),(149,1479823392399705148381)],[(139,2949828288301215024428),(137,2705096915214947099677),(131,2671099136527962033799)]),
    (6,103846940170444,183568080305680849,[(151,175549405335966445),(149,81097055611824592)],[(139,72805869229461847),(137,37683830434108813)]),
    (12,26325190807,9780386824321,[(151,1242226228816)],[(149,7868451379181),(139,669709216323)]),
    (19,843471,506205001,[(151,505361363)],[(149,843637)]),
    (32,22619,22801,[],[(151,22800)])]),
  (163,19180528744528005598576202949542117157359093389512019006369227289584000,[
    (2,190001218928264509319038887359745776041,190001218928264509319038887359745776041,[(157,146356977718810427945985287610024465483),(151,144694582056505633078189168901128268724),(149,60814767880016557957798762829528106146),(139,78504204270189719884782746120431164543),(137,69596589063446028108497647748854611875),(131,27435640143595329764732729029628228718),(127,118060153518449185466886212977827030038),(113,77360508826693334164749250167070114311),(109,37181452235351820904533744054491114325)],[]),
    (3,270693983283143808901935232,1252409935532773708655412732769,[(157,725258607643101623487661217394),(151,157752788686905227457495082168),(149,758068767789262334890835381422)],[(139,952417534433157916322860063277),(137,1122958431726839402363575090829),(131,1178262246324609960156263537705),(127,114921365527218369942960558280)]),
    (5,12365969190493993867,4524769611454727247001,[(157,1121968106828321349088),(151,3790122135396422774899)],[(149,2544151122012042710883),(139,605847470877976263547),(137,987450387794691395584)]),
    (6,75467065525296,241076754832688329,[(157,237966591822554251),(151,154472671729554690)],[(149,68128262682774946),(139,21585983430492770)]),
    (7,127058298734,12477447069649,[(157,9198757278172)],[(151,1877007300070),(149,1401682491406)]),
    (10,24291934429,12477447069649,[(157,9198757278172)],[(151,1877007300070),(149,1401682491406)]),
    (19,20680338,562021849,[(157,145675589)],[(151,416346259)]),
    (32,24461,24649,[],[(157,24648)])]),
  (169,41640927904370300154508936603455936348626591748630593262827592445686864000,[
    (2,424892044920887109510777223993021254409,424892044920887109510777223993021254409,[(163,118980647153125826894507980974371565840),(157,351614586080419297326497375756000143918),(151,412704886577908285353062724431974111723),(149,117586447637220413532463189235310237696),(139,337542984187707481180110740182644958021),(137,124033433540494457510232213237666548719),(131,147663665049132959683134745288408528716),(127,191463536641143748026804443175725617028),(113,322870037737283078047072707683004560383)],[]),
    (3,171965195861941058051897266,2063071459927476264198999373609,[(163,703272167283795119306347146177),(157,629827284512729071690432483525),(151,998464697175549343249680193315)],[(149,123128223251380840955978296925),(139,559200105358945872139649071973),(137,1183059199914722522860772031443),(131,1992262702285306022394138897468)]),
    (5,6144255694715216931,6405168299149696213201,[(163,2794561742020523109768),(157,1541200583482366353219)],[(151,868030790069407539090),(149,1287900152578903828464),(139,6318643330148191595860)]),
    (7,209915618308618,331513291193504281,[(163,236210550475525219),(157,326806014958455131)],[(151,128993724813331432),(149,302529583333201060)]),
    (10,17172686995,14932358506081,[(163,10503626335961)],[(157,11349052872446),(151,8012037803754)]),
    (11,35814839,654899281,[(163,351667283)],[(157,303231997)]),
    (20,12620112,654899281,[(163,351667283)],[(157,303231997)]),
    (33,26374,26569,[],[(163,26568)])]),
  (178,7203880527456061926730046032397876988312400372513092634469173493103827472000,[
    (2,928014272127701511249594016754747416729,928014272127701511249594016754747416729,[(167,916534300673577769940077363745303268184),(163,489068306610413510501592661470133363282),(157,586837537411435898245260332636465900627),(151,770380866752911460240003313413177452912),(149,572625895855023782829971102000958734371),(139,309658299902038799390618116351009605903),(137,871895342037396155862077941896383182194),(131,640270903909561557787727589206701789760),(127,410814179613850132700235679808351203140)],[]),
    (3,2209016474938859264651747466,3352776641566189938362909709841,[(167,2822131724363236717095245632275),(163,1668627555851922524557670785247),(157,2477346787814719353620985619917)],[(151,241448149004503481373268617322),(149,3260352908192084797050441769549),(139,24467755626563468832315629061),(137,2916731685411729410921710785992)]),
    (4,25538647422462352983,9245574178095640892809,[(167,5050273478041844216754),(163,2393430659676382929758)],[(157,3738139164221719223406),(151,7080258353744484260749),(149,229046700506851154950)]),
    (5,15681238902039316,416448546376093009,[(167,1956138964296611),(163,100863652976407035)],[(157,97011949908374622),(151,216616804527014740)]),
    (7,791740327838645,416448546376093009,[(167,1956138964296611),(163,100863652976407035)],[(157,97011949908374622),(151,216616804527014740)]),
    (11,56963616999,18264486047809,[(167,1838957181048)],[(163,7161020405737),(157,9264508461023)]),
    (21,21892678,740982841,[(167,578752527)],[(163,162230313)]),
    (35,27688,27889,[],[(167,27888)])]),
  (196,8603769834781171457272804805623074954273764323780252384481978979089202817658786064000,[
    (2,55175398903930201629722173200503211617699689,55175398903930201629722173200503211617699689,[(179,31127321575089489237503760892990108086562204),(173,46979006658052501858739354461172218973365003),(167,21693077879507858326576916674800735608593965),(163,13494288158294947125971420883618874217765538),(157,19830372789562158961325357311990667034005499),(151,12936611663541548963312781804740588978914194),(149,47230002286846968684799791878850638871346556),(139,51103139764289165062050529963407948444632055),(137,6790727874051828321416070120579808132393110),(131,24692445870414541606914882010364469740920320)],[]),
    (3,26731727533727902535996635225,8866090408811807162875694055001,[(179,1894362065438832490778908320606),(173,5336125047075648448824881453197),(167,123029760414864978021187335483)],[(163,1765943409365504290938242799468),(157,5212681334110946058841922927708),(151,372126157678737750750933696357),(149,3027913043539080307595311577182)]),
    (4,15450916382900355200493,399355452854006898917872801,[(179,219152552277769211437625463),(173,336841493262272383182959036),(167,28280935830853154482512775)],[(163,392952297939790822327146247),(157,293963460448014165847129056),(151,326231071657327858394118626)]),
    (5,22053496505104299745,17514821843515937850001,[(179,7101371697797058412951),(173,13954389617382389589805)],[(167,12013375418430792611161),(163,7269880510756662373812),(157,12205448286180910562273)]),
    (8,513063187953799,710569266238627849,[(179,653020274450317894),(173,230366988215891143)],[(167,491403400550195967),(163,46347869260850693)]),
    (11,43774574223,26744298477121,[(179,4738534454437)],[(173,18345432447970),(167,3660331574713)]),
    (12,53123791,958955089,[(179,337359688)],[(173,621595400)]),
    (23,34507956,958955089,[(179,337359688)],[(173,621595400)]),
    (39,31824,32041,[],[(179,32040)])]),
  (223,15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000,[
    (2,15318036855926672251671366576248732209151574823081,15318036855926672251671366576248732209151574823081,[(197,4719860978720687128900157219170355839033073043222),(193,1712787551476136001723838003438373369784861583885),(191,8115649690286744367761414796352498455044588640128),(181,1013690177456397101481136800992254553567980654328),(179,401105861930728691961932416512364979978095916999),(173,6010214400719934252777468599181023834143036624927),(167,4814726633405758864001979253734317707534250238414),(163,3881830033157223993018303705742885090301387078317),(157,11781384344787125341684683660697126261556069434702),(151,6208235541670031063448756569059012075995338052721),(149,12612662210095922199925795280114716669667618024680)],[]),
    (3,134275138725427520236127880938874,1227657931179473253058276582861287769,[(197,512744657334331777650070992079121169),(193,193563183704718151231207773930691913),(191,915535804272600787333227507834878294),(181,1138958980503309119179916927428527226)],[(179,291770392494981081178451864126859535),(173,999961410213946305023711668849359258),(167,473428988125613497674415169015495355),(163,384668308068392292962104428180218325)]),
    (4,1007030158380390723178535,1656796707360559855472114209,[(197,975618417205052291404164653),(193,476636514163487863063147356),(191,541169089797659911674726924)],[(181,449334231094855905371317565),(179,1245661267760553257336638410),(173,1281970602060070337566347718)]),
    (5,27894209797358485960,55357569827276549683321,[(197,51964138957656334998670),(193,7837950636770289753546)],[(191,48844736031638520264149),(181,52194376679428141484329),(179,5231507176336362549268)]),
    (6,6850114097992364214,55357569827276549683321,[(197,51964138957656334998670),(193,7837950636770289753546)],[(191,48844736031638520264149),(181,52194376679428141484329),(179,5231507176336362549268)]),
    (9,883827590258643,1727710428116368081,[(197,1520121628448594514),(193,1056134834444138130)],[(191,634518360678246198),(181,244646032661757319)]),
    (13,48923246138,52736803764121,[(197,35996751570810)],[(193,27602263850984),(191,41874592106447)]),
    (26,45406313,1445596441,[(197,1400189910)],[(193,45406530)]),
    (44,38569,38809,[],[(197,38808)])]),
  (235,192226237406962169339840113515698087183553090183980154890492644854171736186789073333242336529320464000,[
    (2,2653123511217077394116111169059405251449722894167679929,2653123511217077394116111169059405251449722894167679929,[(223,2400076701232911252020096463860250651364741581713431786),(211,2613911560219102574922283511341899160942907735829764487),(199,1822971408303241733640549100025413926212645133968904090),(197,1679352187715414109780264136358687160242790149069263765),(193,430565427939199249575341405593817411071802595915155445),(191,2026151175201002609579640283160961330703360100641746740),(181,996429647508162762345613132203135503001660220684323856),(179,2646333581816627959132261691332028726665263068403136071),(173,904911116392259214779553704225280123184829807332810208),(167,2473705427307456828111486203487099385185813202948911083),(163,2606290174367334863428450506697673117649808707056210100),(157,624289681733905995613349214188995515372160849777781800)],[]),
    (3,9705934861593438633861853504153362769,145261328693962618525725407217208261858681,[(223,63813448624510996889400495607535476051494),(211,2760294783924268890473342793417896937006),(199,114489447013862307755484493069960462340172),(197,21151582582637603578780032368379599777459)],[(193,70164080266900465314903796790571855549448),(191,12415362047854374731043880916182543254718),(181,57535209582517595250139277923460651563696),(179,1790775095475023698313458876152344291195),(173,91663786084205219468637443305963955810854)]),
    (4,1035778229603627643649676916,151478760955783006982640255029929,[(223,85393946884804054329492588017234),(211,25626963175107423656100411061868),(199,67280117331665041534750623613581)],[(197,1955496385860168685055084330181),(193,101528061049211483592273526996086),(191,111729132967797186258295660270972),(181,60922565072903662891952870799864)]),
    (5,643242562318228957811549,4623752661877934342133642289,[(223,2482725242362898968482223982),(211,2125922979911531995765496230),(199,4516101341096856706128308631)],[(197,4272762547680392674687284223),(193,4323852357679242045143256513),(191,773646178780814978327999576)]),
    (6,13762698125823746463,126744131517171523317169,[(223,61194204543169745517610),(211,43661974014035166620593)],[(199,81191008518158814259992),(197,91130105023452142200064),(193,103055102452698701353247)]),
    (9,1771669778298665,3402618366054700081,[(223,1515848042019260906),(211,2977759187309881282)],[(199,1131685727615627251),(197,1179943775164630722)]),
    (14,91416571832,87676012421209,[(223,17463268978505)],[(211,18777448360015),(199,51435295082688)]),
    (27,61216150,2213984809,[(223,1570789922)],[(211,643194886)]),
    (47,49460,49729,[],[(223,49728)])]),
  (256,16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000,[
    (2,21310053175394693153800287895881919276804802911604269801,21310053175394693153800287895881919276804802911604269801,[(233,1864124270661633070924083464745035543950818932513191941),(229,963891728457432393753251900021584495424972683707887492),(227,15702666829741242776878979436950774805260695269724118930),(223,11513573744022695321770116736442627181909779899635695892),(211,5515503756431190880960461746686897325455891465834460163),(199,1338302119825423647723575566199296311744994945611469887),(197,15729541685236836303016389163993750408496750346718954694),(193,16305345795911947960387178322116850957293180697029001949),(191,18251490130895731684726021636107304290007567417918242645),(181,2030767864643394036389746918926264521296193482800541202),(179,9592550074864007345502997794148276325000957285792215703),(173,7742507876281930346968636793070934218182212130735568506)],[]),
    (3,31973888270770554903588716219737312705,678311399051568529298182432600772026625569,[(233,88648149280165018979362382053500295251495),(229,131585245562662928787597679045930737912357),(227,293076228696154044058583199352279073934904),(223,281396452018618085210269733647447704745430)],[(211,139574823717154136180693364144014566966529),(199,570520847443489926362058040581462959593052),(197,16621766613363953499512265026239640220591),(193,136303278528309228215439220060049360232285),(191,377207405294788266601031413891391741020063)]),
    (4,73622990019127568485771367522,499169179905855691227448986439201,[(233,276354857729013219170222452732904),(229,312250830030542706947335797394244),(227,479591448675097587014856574368452)],[(223,413747600525638274180140758351011),(211,367125527882063267975822412164264),(199,168919122747364261461555108893001),(197,477856511939559139387311828292128)]),
    (5,470518200372714943182593,12862201548760743415894482889,[(233,10457453888646879729487862739),(229,8025232826899783081330780880),(227,11401728004508009814885369198)],[(223,9163306651440721062927260548),(211,12571277334129399362081546426),(199,12692009038178924028759594653)]),
    (6,216649693444010797391,324794867522556082318489,[(233,33539023141547079472406),(229,201240152467399405554668)],[(227,128974996201101177131342),(223,193848894368868558048880),(211,91986668866195944429681)]),
    (7,10321238361400413,7295318333428181809,[(233,2444762777727696433),(229,6091558116438535212)],[(227,1063384424350930031),(223,4990931348339201941)]),
    (9,1727656006504020,7295318333428181809,[(233,2444762777727696433),(229,6091558116438535212)],[(227,1063384424350930031),(223,4990931348339201941)]),
    (10,1609158587447,146701488737521,[(233,129169405646489)],[(229,72199590450729),(227,92033981377823)]),
    (14,231049749222,146701488737521,[(233,129169405646489)],[(229,72199590450729),(227,92033981377823)]),
    (15,175624668,2846969449,[(233,2401745359)],[(229,445224089)]),
    (29,81650395,2846969449,[(233,2401745359)],[(229,445224089)]),
    (51,54006,54289,[],[(233,54288)])]),
  (280,22758455867693502107120707756904220003315214360678005312879915227694429505545426681153113044812707729207780780605464288000,[
    (2,9364243369121264725005323824006545962933022387126028633978681,9364243369121264725005323824006545962933022387126028633978681,[(257,6121231320107959310543760785197090371536786954596833960726575),(251,3891450225345055344603488564250017933930405217652839727404261),(241,7784054507690547010610303442141768204583363248746486156376280),(239,7277653680527307031339810936767959155695552648442530578039873),(233,3072542635417065861344283985282996615110352516750648346019677),(229,4549892661185138063597865239711042717254312664212566686252680),(227,3439558971595765053662515554677402927292074651577448503858303),(223,2444016865165695969471417038584748538134844810121030498107931),(211,5412082975019861697605893562936871008562916355049074431861491),(199,3062692359204530711806998665905729231885773236990387183841112),(197,8856085556877471184567249872774672279046889141041681799400127),(193,9105557057359183020743988534068487604430563796657756104129180),(191,532884768353272815139690585747035153067321468042916461833276)],[]),
    (3,6692980242656005413463385135412379283485036,177565622122365741117092201358374643392213811361,[(257,12699965160805701237522802150175806074048328436),(251,6769934196884533740151036771841969070778203122),(241,46093505358704365951385119400151762167049596837),(239,137384021107787922632129861855243559544106184995),(233,11002795277489700549243827761969686315301576036)],[(229,154821809384318589402145722143176564033210356604),(227,72543838943508385219915484930747792363385378268),(223,2913663006532414582065741042619672806773642544),(211,149770765300399324148807222331252321571043171632),(199,116262190753032027005001987046319439623158806969)]),
    (4,1088473515289391293677157053649492,100713531314604958634733957331145002441,[(257,41235991874833258586187685023333499387),(251,30267932285372141502357942701034895894),(241,82953713341013181868890649003368498679),(239,31726322761768905055468266105576288474)],[(233,899741433579240821121147365131155965),(229,43299847009383562429753662248774722546),(227,71716540288513259469120167213640931797),(223,40504949351326171302352332575014580)]),
    (5,62014333286138339860450729540,2025247467566308565117616628750729,[(257,1953435183216200393010461968656947),(251,608882593659996675162184355250989),(241,1602316964749350238189506367389568)],[(239,821182342681382900801616196118689),(233,531557979799818208925581965832289),(229,56152815885307539018726084136526),(227,502214522706869740244772948867178)]),
    (6,594013904431000812308185,39303061723812000332193844801,[(257,33712481020164500095688202446),(251,38864496424978016169505438698),(241,9744392982608646627702542400)],[(239,23474085778777861090196691396),(233,23373046984716432992408743565),(229,28043743704002544353273760698)]),
    (7,22779672558045706329,749472010903911068289961,[(257,480497695676332937466705),(251,625299555707723329511043)],[(241,507368846898828864759439),(239,622397267366431355112876),(233,12852667062416718019819)]),
    (10,10002339120921305,13805227779180148249,[(257,6742821967877660260),(251,5568677537694720837)],[(241,12920786179236460440),(239,2378169873551454960)]),
    (16,1047222152047,241683930238969,[(257,81998140664129)],[(251,38101058636108),(241,121584730938731)]),
    (32,148808109,4161153049,[(257,2619833584)],[(251,1541319464)]),
    (56,65737,66049,[],[(257,66048)])]),
  (300,9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000,[
    (2,9985723837481020369583031611126157294368059242334428391411476504721,9985723837481020369583031611126157294368059242334428391411476504721,[(281,2638418414424418737992309982180127146723076201831577355023589294943),(277,457321658889185387255337265981536534197100968050713307451158342186),(271,8744595759315870740172294930711136205562192699612669940998165717353),(269,4255741869571691756299264961174107112961630974894645418978987630479),(263,3708933642364713879266111482332289133132036172198727750925302417019),(257,3616081132869097869758617845461936292248107328773408503774163046222),(251,338558215216575284668963278699790034773577793076718449612782556056),(241,1206587522450402041179279210875903856543018194636852300251816292938),(239,7492308471958851753288450286053200212216632814691075646419233907658),(233,8837776694050140299466291566457101911617390456182368718350653412272),(229,2746212108543911744057635855450152371224350229647549174518722262182),(227,194176003515612226325412829170921415299283808356830081084327261498),(223,9872270239617062186052005190721840318934852190676060999323409497036),(211,5805361292098588311716214981486901220775105621377372701756547390483)],[]),
    (3,248063273308960905474534077436364315221117295827,87529248563280296212441671263954675281878411102728161,[(281,66343359345294036904527824919598578550742024874142649),(277,36078764799630725388196024150778643213647623557533443),(271,63140814128149991595195256875883917526767806312554738),(269,87433688653432461834796490959234557824307780590751882),(263,2932025458241704323096001855145845431162981661221373)],[(257,5792522906782815405904442839327558110752479748823219),(251,7242583018688277712345175986079518138512597531444293),(241,14218736939697140110610822271920462135371684522550235),(239,23795831672050204301097787382187849520356608708080489),(233,593320257718638195696707160292790814045778247634032),(229,42545347073435189078300150655368979861846278656176290)]),
    (4,9968574376792740593807391326064487,538238291772080501749544836143937862809,[(281,480509285135668225191283223229929557948),(277,46010047775066480873923348150869794239),(271,451156860652734897498675543200455752191),(269,347722718919876995837367117647030958812)],[(263,168142563989809242316704951920632210088),(257,52879351319611657645881034409877708849),(251,446500021315284571085164708042580665767),(241,160032317980269936549179417974374803341)]),
    (5,121120493885942768877807039063,9267028662937630236213991428245689,[(281,4581933689159813351553683962337609),(277,8517492244084381357094701058194043),(271,837226279307078833584507742628915)],[(269,5269429131234114145731276396216154),(263,1595929468879310838291446542428872),(257,1685768889539518043999320307807415),(251,5313306286608674138387038275124058)]),
    (6,7763531512565760446613548,147093358247291792768590838689,[(281,122673114921298604847928013948),(277,51334774950096829448543907498),(271,117977521741240938457279649816)],[(269,103758741380253382046781860107),(263,113625254442178545004533491911),(257,79004025554098871269296431475)]),
    (8,52705360575489240620,2227033842257896300755361,[(281,1409788206902913420463985),(277,1644886052319716132836448)],[(271,403947628881924764400841),(269,1234669457993394589591117),(263,1987810180675739994973691)]),
    (9,7698817017817106,32196993483466528369,[(281,10650235848009298951),(277,6049236378131520976)],[(271,4148638353699483367),(269,11348882903626225074)]),
    (12,729228643004595,32196993483466528369,[(281,10650235848009298951),(277,6049236378131520976)],[(271,4148638353699483367),(269,11348882903626225074)]),
    (17,256917695280,444949537505929,[(281,368667804888336)],[(277,147415738416221),(271,373815531707300)]),
    (34,165580903,6058598569,[(281,2081964686)],[(277,3976633882)]),
    (60,78621,78961,[],[(281,78960)])])
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 250000000 in
private theorem full : box 50 cases288 = true := by decide +kernel

end E288Window

theorem result : OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1_H1_R1.H2 := by

  intro b c d hb hb' hc hcd hu _ hch hs
  by_contra! hn
  exact E288Window.box_sound hb hc hcd hu hch
    (hs c (Finset.mem_Icc.mpr ⟨le_rfl,hcd.le⟩)) hn _ _ hb' E288Window.full

end Child1

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1.H1 :=
  OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1_H1_R1.main Child0.result Child1.result
