-- Credit: @GusEllerm

import OMAStatements.S_oeis_a262961

namespace OMA.A262961Alg

open Finset
open scoped BigOperators

noncomputable def cSeq (j : ℕ) : ℝ :=
  ((2 * j).factorial : ℝ) ^ 3 / (j.factorial : ℝ) ^ 4

noncomputable def alphaSeq (l : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (4 * (l - 1))) *
    ∑ k ∈ Finset.Icc 1 l, cSeq (l - k) * cSeq (k - 1)

noncomputable def crandallSum (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else ∑ j ∈ Finset.Icc 1 (n - 1), alphaSeq j * alphaSeq (n - j)

private def cQ (j : ℕ) : ℚ :=
  ((2 * j).factorial : ℚ) ^ 3 / (j.factorial : ℚ) ^ 4

private def Fb (n k : ℕ) : ℚ :=
  if k ≤ n then cQ k * cQ (n - k) / ((4 : ℚ) ^ n * (n.factorial : ℚ) ^ 2) else 0

private def bSeq (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), Fb n k

private def dSeq (n : ℕ) : ℚ :=
  bSeq n / (4 : ℚ) ^ n

private def Gb (n k : ℕ) : ℚ :=
  if k ≤ n then
    ((k : ℚ) * (4 - 18 * (k : ℚ) + 24 * (n : ℚ) + 24 * (k : ℚ) ^ 2 - 66 * (n : ℚ) * (k : ℚ)
      + 46 * (n : ℚ) ^ 2 - 8 * (k : ℚ) ^ 3 + 36 * (n : ℚ) * (k : ℚ) ^ 2
      - 52 * (n : ℚ) ^ 2 * (k : ℚ) + 24 * (n : ℚ) ^ 3) / ((n - k + 1 : ℕ) : ℚ)) * Fb n k
  else if k = n + 1 then
    -((n + 1 : ℚ) ^ 3 * Fb (n + 1) (n + 1))
  else 0

private def Fe (n m : ℕ) : ℚ :=
  if 2 * m ≤ n then
    ((2 * m).factorial : ℚ) * ((n + m).factorial : ℚ) /
      (((m.factorial : ℚ) ^ 5) * (16 : ℚ) ^ m * ((n - 2 * m).factorial : ℚ))
  else 0

private def eSeq (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), Fe n m

private def Ge (n m : ℕ) : ℚ :=
  if 2 * m ≤ n then
    if m = 0 then 0 else
      (-12 * (m : ℚ) ^ 4 * (3 * (n : ℚ) + 1) /
        (((n + m : ℕ) : ℚ) * ((n - 2 * m + 1 : ℕ) : ℚ))) * Fe n m
  else if 2 * m = n + 1 then
    -((n + 1 : ℚ) ^ 3 * Fe (n + 1) m)
  else 0

private lemma fac_ne_zero (n : ℕ) : (n.factorial : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma cQ_succ (j : ℕ) :
    cQ (j + 1) = (8 * (2 * (j : ℚ) + 1) ^ 3 / ((j : ℚ) + 1)) * cQ j := by
  unfold cQ
  have h2 : (2 * (j + 1)).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have h1 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
  rw [h2, h1]
  push_cast
  have hj : (j : ℚ) + 1 ≠ 0 := by positivity
  have hf : (j.factorial : ℚ) ≠ 0 := fac_ne_zero j
  field_simp [hj, hf]
  ring

private lemma Fb_step_n {n k : ℕ} (hkn : k ≤ n) :
    Fb (n + 1) k = (2 * (2 * (n - k : ℕ) + 1 : ℚ) ^ 3 /
      (((n : ℚ) + 1) ^ 2 * ((n - k : ℕ) + 1 : ℚ))) * Fb n k := by
  have hk1 : k ≤ n + 1 := by omega
  simp only [Fb, if_pos hkn, if_pos hk1]
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  rw [hsub, cQ_succ, pow_succ, Nat.factorial_succ]
  push_cast
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((n - k : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := fac_ne_zero n
  have h4 : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h1, h2, h3, h4]
  ring

private lemma Fb_step_k {n k : ℕ} (hk : k < n) :
    Fb n (k + 1) = (((2 * (k : ℚ) + 1) ^ 3 * ((n - (k + 1) : ℕ) + 1 : ℚ)) /
      (((k : ℚ) + 1) * (2 * ((n - (k + 1) : ℕ) : ℚ) + 1) ^ 3)) * Fb n k := by
  have hkn : k ≤ n := by omega
  have hk1 : k + 1 ≤ n := by omega
  simp only [Fb, if_pos hkn, if_pos hk1]
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  rw [hsub, cQ_succ k, cQ_succ (n - (k + 1))]
  have h1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have h2 : ((n - (k + 1) : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have h3 : 2 * ((n - (k + 1) : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have h4 : (4 : ℚ) ^ n * (n.factorial : ℚ) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (fac_ne_zero n))
  field_simp [h1, h2, h3, h4]

private lemma WZ_b (n k : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℚ) ^ 3 * Fb (n + 1) k
      - 2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * Fb n k
      + 64 * (n : ℚ) ^ 3 * Fb (n - 1) k) =
    Gb n (k + 1) - Gb n k := by
  by_cases hkn : k < n
  · -- Main interior case: k < n (so k + 1 ≤ n and k ≤ n - 1)
    have hk_le_n : k ≤ n := by omega
    have hk1_le_n : k + 1 ≤ n := by omega
    have hk_le_nm1 : k ≤ n - 1 := by omega
    have hnm1_add : (n - 1) + 1 = n := by omega
    have hFb_up := Fb_step_n hk_le_n
    have hFb_dn : Fb n k = (2 * (2 * ((n - 1) - k : ℕ) + 1 : ℚ) ^ 3 /
        ((((n - 1 : ℕ) : ℚ) + 1) ^ 2 * (((n - 1) - k : ℕ) + 1 : ℚ))) * Fb (n - 1) k := by
      simpa [hnm1_add] using Fb_step_n hk_le_nm1
    have hFb_k := Fb_step_k hkn
    simp only [Gb, if_pos hk_le_n, if_pos hk1_le_n]
    have hc_sub1 : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk_le_n
    have hc_sub2 : ((n - (k + 1) : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk1_le_n]; push_cast; ring
    have hc_sub3 : (((n - 1) - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk_le_nm1, Nat.cast_sub hn]; push_cast; ring
    have hc_nm1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub hn
    have hF_dn_eq : Fb (n - 1) k =
        (((n : ℚ) ^ 2 * ((n : ℚ) - (k : ℚ))) / (2 * (2 * (n : ℚ) - 2 * (k : ℚ) - 1) ^ 3)) * Fb n k := by
      rw [hFb_dn, hc_sub3, hc_nm1]
      have heq1 : 2 * ((n : ℚ) - (k : ℚ) - 1) + 1 = 2 * (n : ℚ) - 2 * (k : ℚ) - 1 := by ring
      have heq2 : (n : ℚ) - 1 + 1 = (n : ℚ) := by ring
      have heq3 : (n : ℚ) - (k : ℚ) - 1 + 1 = (n : ℚ) - (k : ℚ) := by ring
      rw [heq1, heq2, heq3]
      set d1 : ℚ := 2 * (n : ℚ) - 2 * (k : ℚ) - 1 with hd1_def
      set d3 : ℚ := (n : ℚ) - (k : ℚ) with hd3_def
      have hd1 : d1 ≠ 0 := by
        rw [hd1_def]
        have : (k : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hk1_le_n
        linarith
      have hd2 : (n : ℚ) ≠ 0 := by positivity
      have hd3 : d3 ≠ 0 := by
        rw [hd3_def]
        have : (k : ℚ) < (n : ℚ) := by exact_mod_cast hkn
        linarith
      field_simp [hd1, hd2, hd3]
    rw [hFb_up, hF_dn_eq, hFb_k, hc_sub1, hc_sub2]
    have hsub_nkp1 : ((n - k + 1 : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) + 1 := by
      push_cast [Nat.cast_sub hk_le_n]; ring
    have hsub_nk : ((n - (k + 1) + 1 : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      push_cast [Nat.cast_sub hk1_le_n]; ring
    have heq1 : 2 * ((n : ℚ) - (k : ℚ) - 1) + 1 = 2 * (n : ℚ) - 2 * (k : ℚ) - 1 := by ring
    have heq3 : (n : ℚ) - (k : ℚ) - 1 + 1 = (n : ℚ) - (k : ℚ) := by ring
    rw [hsub_nkp1, hsub_nk, heq1, heq3]
    push_cast
    set d3 : ℚ := (n : ℚ) - (k : ℚ) + 1 with hd3_def
    set d4 : ℚ := (n : ℚ) - (k : ℚ) with hd4_def
    set d6 : ℚ := 2 * (n : ℚ) - 2 * (k : ℚ) - 1 with hd6_def
    have hd1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hd2 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hd3 : d3 ≠ 0 := by
      rw [hd3_def]
      have : (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hk_le_n
      linarith
    have hd4 : d4 ≠ 0 := by
      rw [hd4_def]
      have : (k : ℚ) < (n : ℚ) := by exact_mod_cast hkn
      linarith
    have hd6 : d6 ≠ 0 := by
      rw [hd6_def]
      have : (k : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hk1_le_n
      linarith
    field_simp [hd1, hd2, hd3, hd4, hd6]
    rw [hd3_def, hd4_def, hd6_def]
    ring
  · by_cases hkeq : k = n
    · -- Boundary k = n: Fb (n - 1) n = 0, Gb n (n + 1) = -(n+1)^3 Fb (n+1) (n+1)
      subst hkeq
      have hFb_up := Fb_step_n (le_refl k)
      have hFb_nm1 : Fb (k - 1) k = 0 := by
        simp only [Fb, if_neg (by omega : ¬ k ≤ k - 1)]
      have hFb_symm : Fb (k + 1) (k + 1) = Fb (k + 1) 0 := by
        simp only [Fb, if_pos (le_refl (k + 1)), if_pos (Nat.zero_le (k + 1)),
          Nat.sub_self, Nat.sub_zero, mul_comm]
      have hFb_nn : Fb (k + 1) (k + 1) =
          (2 * (2 * (k : ℚ) + 1) ^ 3 / (((k : ℚ) + 1) ^ 3)) * Fb k k := by
        have h1 : Fb (k + 1) (k + 1) =
            (2 * (2 * (k : ℚ) + 1) ^ 3 / (((k : ℚ) + 1) ^ 3)) * Fb k 0 := by
          have hstep := Fb_step_n (n := k) (k := 0) (Nat.zero_le k)
          rw [hFb_symm, hstep]
          simp only [Nat.sub_zero]
          have hd : (k : ℚ) + 1 ≠ 0 := by positivity
          field_simp [hd]
        have h2 : Fb k 0 = Fb k k := by
          simp only [Fb, if_pos (Nat.zero_le k), if_pos (le_refl k),
            Nat.sub_zero, Nat.sub_self, mul_comm]
        rw [h1, h2]
      rw [hFb_nm1, mul_zero, add_zero]
      simp only [Gb, if_pos (le_refl k), if_neg (by omega : ¬ k + 1 ≤ k), ↓reduceIte,
        Nat.sub_self, zero_add]
      rw [hFb_up, hFb_nn]
      simp only [Nat.sub_self, Nat.cast_zero, zero_add, mul_zero, one_pow, mul_one]
      have hd : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hd]
      ring
    · by_cases hkp1 : k = n + 1
      · -- Boundary k = n + 1: Fb n (n+1) = Fb (n-1) (n+1) = 0, Gb n (n+2) = 0
        subst hkp1
        have h1 : Fb n (n + 1) = 0 := by simp [Fb]
        have h2 : Fb (n - 1) (n + 1) = 0 := by simp only [Fb, if_neg (by omega : ¬ n + 1 ≤ n - 1)]
        simp only [h1, h2, mul_zero, sub_zero, add_zero, Gb,
          if_neg (by omega : ¬ n + 2 ≤ n), if_neg (by omega : ¬ n + 2 = n + 1),
          if_neg (by omega : ¬ n + 1 ≤ n), ↓reduceIte]
        ring
      · -- k > n + 1: everything is 0
        have h1 : Fb (n + 1) k = 0 := by simp only [Fb, if_neg (by omega : ¬ k ≤ n + 1)]
        have h2 : Fb n k = 0 := by simp only [Fb, if_neg (by omega : ¬ k ≤ n)]
        have h3 : Fb (n - 1) k = 0 := by simp only [Fb, if_neg (by omega : ¬ k ≤ n - 1)]
        simp only [h1, h2, h3, mul_zero, add_zero, Gb,
          if_neg (by omega : ¬ k + 1 ≤ n), if_neg (by omega : ¬ k + 1 = n + 1),
          if_neg (by omega : ¬ k ≤ n), if_neg (by omega : ¬ k = n + 1), sub_self]

private lemma dSeq_rec {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℚ) ^ 3 * dSeq (n + 1)
      - ((2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) / 2) * dSeq n
      + 4 * (n : ℚ) ^ 3 * dSeq (n - 1) = 0 := by
  have hsum : ∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℚ) ^ 3 * Fb (n + 1) k
        - 2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * Fb n k
        + 64 * (n : ℚ) ^ 3 * Fb (n - 1) k) = 0 := by
    have hcongr : ∑ k ∈ Finset.range (n + 2),
        ((n + 1 : ℚ) ^ 3 * Fb (n + 1) k
          - 2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * Fb n k
          + 64 * (n : ℚ) ^ 3 * Fb (n - 1) k) =
        ∑ k ∈ Finset.range (n + 2), (Gb n (k + 1) - Gb n k) :=
      Finset.sum_congr rfl fun k _ => WZ_b n k hn
    rw [hcongr, Finset.sum_range_sub (Gb n)]
    have h0 : Gb n 0 = 0 := by simp [Gb]
    have htop : Gb n (n + 2) = 0 := by
      simp only [Gb, if_neg (by omega : ¬ n + 2 ≤ n), if_neg (by omega : ¬ n + 2 = n + 1)]
    rw [h0, htop, sub_self]
  have hs1 : ∑ k ∈ Finset.range (n + 2), Fb (n + 1) k = bSeq (n + 1) := rfl
  have hs2 : ∑ k ∈ Finset.range (n + 2), Fb n k = bSeq n := by
    rw [Finset.sum_range_succ]
    have : Fb n (n + 1) = 0 := by simp [Fb]
    rw [this, add_zero]; rfl
  have hs3 : ∑ k ∈ Finset.range (n + 2), Fb (n - 1) k = bSeq (n - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : Fb (n - 1) (n + 1) = 0 := by simp only [Fb, if_neg (by omega : ¬ n + 1 ≤ n - 1)]
    have h2 : Fb (n - 1) n = 0 := by simp only [Fb, if_neg (by omega : ¬ n ≤ n - 1)]
    rw [h1, h2, add_zero, add_zero]
    have hnm1 : (n - 1) + 1 = n := by omega
    simp only [bSeq, hnm1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2, hs3] at hsum
  unfold dSeq
  have hpow : (4 : ℚ) ^ (n - 1) * 4 = (4 : ℚ) ^ n := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  have h4ne : (4 : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4n : (4 : ℚ) ^ n = (4 : ℚ) ^ (n - 1) * 4 := hpow.symm
  have h4n1 : (4 : ℚ) ^ (n + 1) = (4 : ℚ) ^ (n - 1) * 16 := by
    rw [pow_succ, h4n]; ring
  rw [h4n1, h4n]
  field_simp [h4ne]
  linarith

private lemma Fe_step_n {n m : ℕ} (hm : 2 * m ≤ n) :
    Fe (n + 1) m = (((n + m : ℕ) + 1 : ℚ) / ((n - 2 * m : ℕ) + 1 : ℚ)) * Fe n m := by
  have hm1 : 2 * m ≤ n + 1 := by omega
  simp only [Fe, if_pos hm, if_pos hm1]
  have h1 : n + 1 + m = (n + m) + 1 := by omega
  have h2 : n + 1 - 2 * m = (n - 2 * m) + 1 := by omega
  rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hd1 : ((n - 2 * m : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have hd2 : ((n - 2 * m).factorial : ℚ) ≠ 0 := fac_ne_zero _
  have hd3 : (m.factorial : ℚ) ^ 5 * (16 : ℚ) ^ m ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (fac_ne_zero m)) (pow_ne_zero _ (by norm_num))
  field_simp [hd1, hd2, hd3]

private lemma Fe_step_m {n m : ℕ} (hm : 2 * (m + 1) ≤ n) :
    Fe n (m + 1) = (((2 * (m : ℚ) + 1) * ((n + m : ℕ) + 1 : ℚ) *
      ((n - 2 * (m + 1) : ℕ) + 1 : ℚ) * ((n - 2 * (m + 1) : ℕ) + 2 : ℚ)) /
      (8 * ((m : ℚ) + 1) ^ 4)) * Fe n m := by
  have hm0 : 2 * m ≤ n := by omega
  simp only [Fe, if_pos hm, if_pos hm0]
  have h1 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have h2 : n + (m + 1) = (n + m) + 1 := by omega
  have h3 : n - 2 * m = (n - 2 * (m + 1)) + 2 := by omega
  have h4 : ((n - 2 * (m + 1)) + 2).factorial =
      ((n - 2 * (m + 1)) + 2) * ((n - 2 * (m + 1)) + 1) * (n - 2 * (m + 1)).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [h1, h2, h3, h4, Nat.factorial_succ (n + m), Nat.factorial_succ m, pow_succ (16 : ℚ)]
  push_cast
  have hd1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hd2 : (m.factorial : ℚ) ≠ 0 := fac_ne_zero m
  have hd3 : (16 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd4 : ((n - 2 * (m + 1)).factorial : ℚ) ≠ 0 := fac_ne_zero _
  have hd5 : ((n - 2 * (m + 1) : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have hd6 : ((n - 2 * (m + 1) : ℕ) : ℚ) + 2 ≠ 0 := by positivity
  field_simp [hd1, hd2, hd3, hd4, hd5, hd6]
  ring

private lemma WZ_e (n m : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℚ) ^ 3 * Fe (n + 1) m
      - ((2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) / 2) * Fe n m
      + 4 * (n : ℚ) ^ 3 * Fe (n - 1) m) =
    Ge n (m + 1) - Ge n m := by
  by_cases hm_in : 2 * (m + 1) ≤ n
  · -- Interior: 2*m + 2 ≤ n (so 2*m ≤ n - 1, 2*m ≤ n, 2*(m+1) ≤ n)
    have hm_le_n : 2 * m ≤ n := by omega
    have hm_le_nm1 : 2 * m ≤ n - 1 := by omega
    have hnm1_add : (n - 1) + 1 = n := by omega
    have hFe_up := Fe_step_n hm_le_n
    have hFe_dn : Fe n m = ((((n - 1) + m : ℕ) + 1 : ℚ) / (((n - 1) - 2 * m : ℕ) + 1 : ℚ)) * Fe (n - 1) m := by
      simpa [hnm1_add] using Fe_step_n hm_le_nm1
    have hFe_m := Fe_step_m hm_in
    have hFe_dn_eq : Fe (n - 1) m =
        ((((n : ℚ) - 2 * (m : ℚ)) / ((n : ℚ) + (m : ℚ)))) * Fe n m := by
      rw [hFe_dn]
      have h1 : (((n - 1) + m : ℕ) : ℚ) + 1 = (n : ℚ) + (m : ℚ) := by
        rw [Nat.cast_add, Nat.cast_sub hn]; push_cast; ring
      have h2 : (((n - 1) - 2 * m : ℕ) : ℚ) + 1 = (n : ℚ) - 2 * (m : ℚ) := by
        rw [Nat.cast_sub hm_le_nm1, Nat.cast_sub hn]; push_cast; ring
      rw [h1, h2]
      have hd1 : (n : ℚ) + (m : ℚ) ≠ 0 := by positivity
      have hd2 : (n : ℚ) - 2 * (m : ℚ) ≠ 0 := by
        have : 2 * (m : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast hm_in
        linarith
      field_simp [hd1, hd2]
    have hsub0 : ((n - 2 * m : ℕ) : ℚ) = (n : ℚ) - 2 * (m : ℚ) := by
      rw [Nat.cast_sub hm_le_n]; push_cast; ring
    have hsub1 : ((n - 2 * (m + 1) : ℕ) : ℚ) = (n : ℚ) - 2 * (m : ℚ) - 2 := by
      rw [Nat.cast_sub hm_in]; push_cast; ring
    simp only [Ge, if_pos hm_in, if_pos hm_le_n, Nat.succ_ne_zero, ↓reduceIte]
    rw [hFe_up, hFe_dn_eq, hFe_m, hsub0, hsub1]
    have hden1 : ((n + (m + 1) : ℕ) : ℚ) = (n : ℚ) + (m : ℚ) + 1 := by push_cast; ring
    have hden2 : ((n - 2 * (m + 1) + 1 : ℕ) : ℚ) = (n : ℚ) - 2 * (m : ℚ) - 1 := by
      push_cast [Nat.cast_sub hm_in]; ring
    have hden3 : ((n + m : ℕ) : ℚ) = (n : ℚ) + (m : ℚ) := by push_cast; ring
    have hden4 : ((n - 2 * m + 1 : ℕ) : ℚ) = (n : ℚ) - 2 * (m : ℚ) + 1 := by
      push_cast [Nat.cast_sub hm_le_n]; ring
    rw [hden1, hden2, hden3, hden4]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, Nat.cast_zero, zero_add, mul_zero, sub_zero, add_zero]
      have hd1 : (n : ℚ) ≠ 0 := by positivity
      have hd2 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hd3 : (n : ℚ) - 1 ≠ 0 := by
        have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm_in
        linarith
      field_simp [hd1, hd2, hd3]
      ring
    · simp only [if_neg hm0]
      push_cast
      set d4 : ℚ := (n : ℚ) - 2 * (m : ℚ) + 1 with hd4_def
      set d5 : ℚ := (n : ℚ) - 2 * (m : ℚ) - 1 with hd5_def
      have hd1 : (n : ℚ) + (m : ℚ) ≠ 0 := by positivity
      have hd2 : (n : ℚ) + (m : ℚ) + 1 ≠ 0 := by positivity
      have hd3 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hd4 : d4 ≠ 0 := by
        rw [hd4_def]
        have : 2 * (m : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast hm_in
        linarith
      have hd5 : d5 ≠ 0 := by
        rw [hd5_def]
        have : 2 * (m : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast hm_in
        linarith
      field_simp [hd1, hd2, hd3, hd4, hd5]
      rw [hd4_def, hd5_def]
      ring
  · by_cases hm_eq1 : 2 * m + 1 = n
    · -- Boundary 2*m + 1 = n (n odd, m = (n-1)/2): 2*(m+1) = n + 1!
      have hm_le_n : 2 * m ≤ n := by omega
      have hm_le_nm1 : 2 * m ≤ n - 1 := by omega
      have hnm1_add : (n - 1) + 1 = n := by omega
      have hFe_up := Fe_step_n hm_le_n
      have hFe_dn : Fe n m = ((((n - 1) + m : ℕ) + 1 : ℚ) / (((n - 1) - 2 * m : ℕ) + 1 : ℚ)) * Fe (n - 1) m := by
        simpa [hnm1_add] using Fe_step_n hm_le_nm1
      have hFe_m1 : Fe (n + 1) (m + 1) =
          (((2 * (m : ℚ) + 1) * ((n + 1 + m : ℕ) + 1 : ℚ) *
            ((n + 1 - 2 * (m + 1) : ℕ) + 1 : ℚ) * ((n + 1 - 2 * (m + 1) : ℕ) + 2 : ℚ)) /
            (8 * ((m : ℚ) + 1) ^ 4)) * Fe (n + 1) m :=
        Fe_step_m (n := n + 1) (m := m) (by omega)
      have hn_eq : (n : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hm_eq1.symm
      have hFe_dn_eq : Fe (n - 1) m = (1 / (3 * (m : ℚ) + 1)) * Fe n m := by
        rw [hFe_dn]
        have h1 : (((n - 1) + m : ℕ) : ℚ) + 1 = 3 * (m : ℚ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hn, hn_eq]; push_cast; ring
        have h2 : (((n - 1) - 2 * m : ℕ) : ℚ) + 1 = 1 := by
          have : (n - 1) - 2 * m = 0 := by omega
          simp [this]
        rw [h1, h2, div_one]
        have hd : 3 * (m : ℚ) + 1 ≠ 0 := by positivity
        field_simp [hd]
      simp only [Ge, if_neg (by omega : ¬ 2 * (m + 1) ≤ n),
        if_pos (by omega : 2 * (m + 1) = n + 1), if_pos hm_le_n]
      rw [hFe_m1, hFe_up, hFe_dn_eq]
      have hs1 : (n - 2 * m : ℕ) = 1 := by omega
      have hs2 : (n + 1 - 2 * (m + 1) : ℕ) = 0 := by omega
      have hs3 : ((n + m : ℕ) : ℚ) = 3 * (m : ℚ) + 1 := by push_cast; linarith
      have hs4 : ((n + 1 + m : ℕ) : ℚ) = 3 * (m : ℚ) + 2 := by push_cast; linarith
      rw [hs1, hs2, hs3, hs4, hn_eq]
      by_cases hm0 : m = 0
      · subst hm0; norm_num; ring
      · simp only [if_neg hm0]
        push_cast
        have hd1 : 3 * (m : ℚ) + 1 ≠ 0 := by positivity
        have hd2 : (m : ℚ) + 1 ≠ 0 := by positivity
        field_simp [hd1, hd2]
        ring
    · by_cases hm_eq0 : 2 * m = n
      · -- Boundary 2*m = n (n even, m = n/2): Fe(n-1, m) = 0, Ge(n, m+1) = 0!
        have hm_le_n : 2 * m ≤ n := by omega
        have hFe_up := Fe_step_n hm_le_n
        have hFe_dn : Fe (n - 1) m = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * m ≤ n - 1)]
        have hn_eq : (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm_eq0.symm
        have hm_pos : m ≠ 0 := by omega
        simp only [hFe_dn, mul_zero, add_zero, Ge,
          if_neg (by omega : ¬ 2 * (m + 1) ≤ n), if_neg (by omega : ¬ 2 * (m + 1) = n + 1),
          if_pos hm_le_n, if_neg hm_pos]
        rw [hFe_up]
        have hs1 : (n - 2 * m : ℕ) = 0 := by omega
        have hs2 : ((n + m : ℕ) : ℚ) = 3 * (m : ℚ) := by push_cast; linarith
        rw [hs1, hs2, hn_eq]
        push_cast
        have hd : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos
        field_simp [hd]
        ring
      · by_cases hm_eqm1 : 2 * m = n + 1
        · -- Boundary 2*m = n + 1: Fe(n, m) = Fe(n-1, m) = 0, Ge(n, m+1) = 0, Ge(n, m) = -(n+1)^3 Fe(n+1, m)
          have h1 : Fe n m = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * m ≤ n)]
          have h2 : Fe (n - 1) m = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * m ≤ n - 1)]
          simp only [h1, h2, mul_zero, sub_zero, add_zero, Ge,
            if_neg (by omega : ¬ 2 * (m + 1) ≤ n), if_neg (by omega : ¬ 2 * (m + 1) = n + 1),
            if_neg (by omega : ¬ 2 * m ≤ n), if_pos hm_eqm1]
          ring
        · -- 2*m > n + 1: all 0
          have h1 : Fe (n + 1) m = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * m ≤ n + 1)]
          have h2 : Fe n m = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * m ≤ n)]
          have h3 : Fe (n - 1) m = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * m ≤ n - 1)]
          simp only [h1, h2, h3, mul_zero, add_zero, Ge,
            if_neg (by omega : ¬ 2 * (m + 1) ≤ n), if_neg (by omega : ¬ 2 * (m + 1) = n + 1),
            if_neg (by omega : ¬ 2 * m ≤ n), if_neg (by omega : ¬ 2 * m = n + 1), sub_self]

private lemma eSeq_rec {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℚ) ^ 3 * eSeq (n + 1)
      - ((2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) / 2) * eSeq n
      + 4 * (n : ℚ) ^ 3 * eSeq (n - 1) = 0 := by
  have hsum : ∑ m ∈ Finset.range (n + 2),
      ((n + 1 : ℚ) ^ 3 * Fe (n + 1) m
        - ((2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) / 2) * Fe n m
        + 4 * (n : ℚ) ^ 3 * Fe (n - 1) m) = 0 := by
    have hcongr : ∑ m ∈ Finset.range (n + 2),
        ((n + 1 : ℚ) ^ 3 * Fe (n + 1) m
          - ((2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) / 2) * Fe n m
          + 4 * (n : ℚ) ^ 3 * Fe (n - 1) m) =
        ∑ m ∈ Finset.range (n + 2), (Ge n (m + 1) - Ge n m) :=
      Finset.sum_congr rfl fun m _ => WZ_e n m hn
    rw [hcongr, Finset.sum_range_sub (Ge n)]
    have h0 : Ge n 0 = 0 := by simp [Ge]
    have htop : Ge n (n + 2) = 0 := by
      simp only [Ge, if_neg (by omega : ¬ 2 * (n + 2) ≤ n),
        if_neg (by omega : ¬ 2 * (n + 2) = n + 1)]
    rw [h0, htop, sub_self]
  have hs1 : ∑ m ∈ Finset.range (n + 2), Fe (n + 1) m = eSeq (n + 1) := rfl
  have hs2 : ∑ m ∈ Finset.range (n + 2), Fe n m = eSeq n := by
    rw [Finset.sum_range_succ]
    have : Fe n (n + 1) = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * (n + 1) ≤ n)]
    rw [this, add_zero]; rfl
  have hs3 : ∑ m ∈ Finset.range (n + 2), Fe (n - 1) m = eSeq (n - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : Fe (n - 1) (n + 1) = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * (n + 1) ≤ n - 1)]
    have h2 : Fe (n - 1) n = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * n ≤ n - 1)]
    rw [h1, h2, add_zero, add_zero]
    have hnm1 : (n - 1) + 1 = n := by omega
    simp only [eSeq, hnm1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2, hs3] at hsum
  exact hsum

private lemma dSeq_eq_eSeq (n : ℕ) : dSeq n = eSeq n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [dSeq, bSeq, Fb, cQ, eSeq, Fe]
    | 1 => norm_num [dSeq, bSeq, Fb, cQ, eSeq, Fe, Finset.sum_range_succ]
    | k + 2 =>
      have hk1 : 1 ≤ k + 1 := by omega
      have h1 := dSeq_rec hk1
      have h2 := eSeq_rec hk1
      have ih1 : dSeq (k + 1) = eSeq (k + 1) := ih (k + 1) (by omega)
      have ih0 : dSeq k = eSeq k := ih k (by omega)
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [ih1, ih0] at h1
      have hne : ((k + 1 : ℕ) + 1 : ℚ) ^ 3 ≠ 0 := by positivity
      have hdiff : ((k + 1 : ℕ) + 1 : ℚ) ^ 3 * (dSeq (k + 2) - eSeq (k + 2)) = 0 := by
        push_cast at h1 h2 ⊢
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

private lemma two_pow_mul_fac_dvd_two_mul_fac (m : ℕ) :
    2 ^ m * m.factorial ∣ (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [h1, pow_succ, Nat.factorial_succ]
    obtain ⟨q, hq⟩ := ih
    refine ⟨(2 * k + 1) * q, ?_⟩
    rw [hq]
    ring

private lemma Fe_diff_mul_fac_sq_int {n m : ℕ} (hm1 : 1 ≤ m) (h2m : 2 * m ≤ n) :
    ∃ z : ℤ, (z : ℚ) = ((n.factorial : ℚ) ^ 2) * (Fe n m - Fe (n - 1) m) := by
  have hdvd1 : 2 ^ m * m.factorial ∣ (2 * m).factorial := two_pow_mul_fac_dvd_two_mul_fac m
  have hdvd2 : (2 * m).factorial ∣ n.factorial := Nat.factorial_dvd_factorial h2m
  have hdvd : 2 ^ m * m.factorial ∣ n.factorial := hdvd1.trans hdvd2
  obtain ⟨q₁, hq₁⟩ := hdvd
  obtain ⟨q₂, hq₂⟩ := hdvd1
  have hq1Q : (n.factorial : ℚ) = (2 : ℚ) ^ m * (m.factorial : ℚ) * (q₁ : ℚ) := by
    exact_mod_cast hq₁
  have hq2Q : ((2 * m).factorial : ℚ) = (2 : ℚ) ^ m * (m.factorial : ℚ) * (q₂ : ℚ) := by
    exact_mod_cast hq₂
  -- Product = 3 * q₁^2 * q₂^2 * C(3m - 1, 2m) * C(n + m - 1, 3m - 1)
  refine ⟨3 * (q₁ : ℤ) ^ 2 * (q₂ : ℤ) ^ 2 * (Nat.choose (3 * m - 1) (2 * m) : ℤ) *
      (Nat.choose (n + m - 1) (3 * m - 1) : ℤ), ?_⟩
  have hchoose1 : (Nat.choose (3 * m - 1) (2 * m) : ℚ) =
      ((3 * m - 1).factorial : ℚ) / (((2 * m).factorial : ℚ) * ((m - 1).factorial : ℚ)) := by
    have hle : 2 * m ≤ 3 * m - 1 := by omega
    have hsub : 3 * m - 1 - 2 * m = m - 1 := by omega
    rw [Nat.cast_choose ℚ hle, hsub]
  have hchoose2 : (Nat.choose (n + m - 1) (3 * m - 1) : ℚ) =
      ((n + m - 1).factorial : ℚ) / (((3 * m - 1).factorial : ℚ) * ((n - 2 * m).factorial : ℚ)) := by
    have hle : 3 * m - 1 ≤ n + m - 1 := by omega
    have hsub : n + m - 1 - (3 * m - 1) = n - 2 * m := by omega
    rw [Nat.cast_choose ℚ hle, hsub]
  have hfac_m : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
    have h : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.factorial_succ]
    rw [Nat.cast_mul, ← h]
  have hfac_nm : ((n + m).factorial : ℚ) = ((n + m : ℕ) : ℚ) * ((n + m - 1).factorial : ℚ) := by
    have h : n + m = (n + m - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.factorial_succ]
    rw [Nat.cast_mul, ← h]
  have h16 : (16 : ℚ) ^ m = ((2 : ℚ) ^ m) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  by_cases h2m_lt : 2 * m ≤ n - 1
  · simp only [Fe, if_pos h2m, if_pos h2m_lt]
    have hfac_sub : ((n - 2 * m).factorial : ℚ) =
        ((n - 2 * m : ℕ) : ℚ) * ((n - 1 - 2 * m).factorial : ℚ) := by
      have h : n - 2 * m = (n - 1 - 2 * m) + 1 := by omega
      conv_lhs => rw [h, Nat.factorial_succ]
      rw [Nat.cast_mul, ← h]
    have hnm_eq : n - 1 + m = n + m - 1 := by omega
    push_cast
    rw [hchoose1, hchoose2, hnm_eq, hq1Q, hfac_nm, hfac_sub, h16]
    have h2m_cast : ((n - 2 * m : ℕ) : ℚ) = (n : ℚ) - 2 * (m : ℚ) := by
      rw [Nat.cast_sub h2m]; push_cast; ring
    have hnm_cast : ((n + m : ℕ) : ℚ) = (n : ℚ) + (m : ℚ) := by push_cast; ring
    rw [h2m_cast, hnm_cast]
    have hq2_sq : ((2 * m).factorial : ℚ) ^ 2 =
        ((2 : ℚ) ^ m) ^ 2 * (m.factorial : ℚ) ^ 2 * (q₂ : ℚ) ^ 2 := by
      rw [hq2Q]; ring
    have h3m_fac : ((3 * m - 1).factorial : ℚ) ≠ 0 := fac_ne_zero _
    have h2m_fac : ((2 * m).factorial : ℚ) ≠ 0 := fac_ne_zero _
    have hm1_fac : ((m - 1).factorial : ℚ) ≠ 0 := fac_ne_zero _
    have hm_fac : (m.factorial : ℚ) ≠ 0 := fac_ne_zero _
    have hsub_fac : ((n - 1 - 2 * m).factorial : ℚ) ≠ 0 := fac_ne_zero _
    have h2p : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hn2m : (n : ℚ) - 2 * (m : ℚ) ≠ 0 := by
      have : 2 * (m : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ n)
      linarith
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    -- Clear denominators using hfac_m and hq2Q
    have hlhs_eq : (3 : ℚ) * (q₁ : ℚ) ^ 2 * (q₂ : ℚ) ^ 2 *
        (((3 * m - 1).factorial : ℚ) / (((2 * m).factorial : ℚ) * ((m - 1).factorial : ℚ))) *
        (((n + m - 1).factorial : ℚ) / (((3 * m - 1).factorial : ℚ) *
          (((n : ℚ) - 2 * (m : ℚ)) * ((n - 1 - 2 * m).factorial : ℚ)))) =
        3 * (m : ℚ) * (q₁ : ℚ) ^ 2 * ((2 * m).factorial : ℚ) * ((n + m - 1).factorial : ℚ) /
          (((2 : ℚ) ^ m) ^ 2 * (m.factorial : ℚ) ^ 3 *
            (((n : ℚ) - 2 * (m : ℚ)) * ((n - 1 - 2 * m).factorial : ℚ))) := by
      have hq2_expr : (q₂ : ℚ) ^ 2 =
          ((2 * m).factorial : ℚ) ^ 2 / (((2 : ℚ) ^ m) ^ 2 * (m.factorial : ℚ) ^ 2) := by
        rw [hq2_sq]; field_simp [h2p, hm_fac]
      rw [hq2_expr, hfac_m]
      field_simp [h3m_fac, h2m_fac, hm1_fac, h2p, hsub_fac, hn2m, hm0]
    rw [hlhs_eq]
    set d : ℚ := (n : ℚ) - 2 * (m : ℚ) with hd_def
    have hd : d ≠ 0 := by rw [hd_def]; exact hn2m
    field_simp [hm_fac, h2p, hsub_fac, hd]
    rw [hd_def]
    ring
  · -- 2 * m = n: Fe (n - 1) m = 0
    have h2m_eq : 2 * m = n := by omega
    simp only [Fe, if_pos h2m, if_neg h2m_lt, sub_zero]
    push_cast
    rw [hchoose1, hchoose2, hq1Q, hfac_nm, h16]
    have hs0 : n - 2 * m = 0 := by omega
    have hnm_cast : ((n + m : ℕ) : ℚ) = 3 * (m : ℚ) := by
      have : n + m = 3 * m := by omega
      exact_mod_cast this
    rw [hs0, Nat.factorial_zero, Nat.cast_one, hnm_cast]
    have hq2_expr : (q₂ : ℚ) ^ 2 =
        ((2 * m).factorial : ℚ) ^ 2 / (((2 : ℚ) ^ m) ^ 2 * (m.factorial : ℚ) ^ 2) := by
      rw [hq2Q]; field_simp [pow_ne_zero m (by norm_num : (2 : ℚ) ≠ 0), fac_ne_zero m]
    have h3m_fac : ((3 * m - 1).factorial : ℚ) ≠ 0 := fac_ne_zero _
    have h2m_fac : ((2 * m).factorial : ℚ) ≠ 0 := fac_ne_zero _
    have hm1_fac : ((m - 1).factorial : ℚ) ≠ 0 := fac_ne_zero _
    have hm_fac : (m.factorial : ℚ) ≠ 0 := fac_ne_zero _
    have h2p : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    rw [hq2_expr]
    have hstep1 : (3 : ℚ) * (q₁ : ℚ) ^ 2 *
        (((2 * m).factorial : ℚ) ^ 2 / (((2 : ℚ) ^ m) ^ 2 * (m.factorial : ℚ) ^ 2)) *
        (((3 * m - 1).factorial : ℚ) / (((2 * m).factorial : ℚ) * ((m - 1).factorial : ℚ))) *
        (((n + m - 1).factorial : ℚ) / (((3 * m - 1).factorial : ℚ) * 1)) =
        3 * (m : ℚ) * (q₁ : ℚ) ^ 2 * ((2 * m).factorial : ℚ) * ((n + m - 1).factorial : ℚ) /
          (((2 : ℚ) ^ m) ^ 2 * (m.factorial : ℚ) ^ 3) := by
      rw [hfac_m]
      field_simp [h3m_fac, h2m_fac, hm1_fac, h2p, hm0]
    rw [hstep1]
    field_simp [hm_fac, h2p]

private lemma alphaQ_int (n : ℕ) : ∃ z : ℤ, (z : ℚ) = ((n.factorial : ℚ) ^ 2) * eSeq n := by
  induction n with
  | zero => exact ⟨1, by norm_num [eSeq, Fe]⟩
  | succ k ih =>
    obtain ⟨z₀, hz₀⟩ := ih
    have hdiff : ((k + 1).factorial : ℚ) ^ 2 * (eSeq (k + 1) - eSeq k) =
        ∑ m ∈ Finset.Icc 1 (k + 1),
          if 2 * m ≤ k + 1 then ((k + 1).factorial : ℚ) ^ 2 * (Fe (k + 1) m - Fe k m) else 0 := by
      have hek : eSeq k = ∑ m ∈ Finset.range (k + 2), Fe k m := by
        rw [Finset.sum_range_succ]
        have : Fe k (k + 1) = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * (k + 1) ≤ k)]
        rw [this, add_zero]; rfl
      rw [show eSeq (k + 1) = ∑ m ∈ Finset.range (k + 2), Fe (k + 1) m from rfl, hek,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_range_succ']
      have hm0 : Fe (k + 1) 0 - Fe k 0 = 0 := by
        simp only [Fe, mul_zero, Nat.zero_le, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
          add_zero, Nat.sub_zero, one_mul, pow_zero, one_pow, mul_one,
          div_self (fac_ne_zero _), sub_self]
      rw [hm0, mul_zero, add_zero]
      have hIcc : ∑ m ∈ Finset.range (k + 1),
          ((k + 1).factorial : ℚ) ^ 2 * (Fe (k + 1) (m + 1) - Fe k (m + 1)) =
          ∑ m ∈ Finset.Icc 1 (k + 1),
            ((k + 1).factorial : ℚ) ^ 2 * (Fe (k + 1) m - Fe k m) := by
        refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
        · intro a _ b _ h; omega
        · intro m hm; refine ⟨m - 1, ?_, by simp only [Finset.mem_Icc] at hm; omega⟩
          simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
        · intro m _; rfl
      rw [hIcc]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with h2m
      · rfl
      · have h1 : Fe (k + 1) m = 0 := by simp only [Fe, if_neg h2m]
        have h2 : Fe k m = 0 := by simp only [Fe, if_neg (by omega : ¬ 2 * m ≤ k)]
        rw [h1, h2, sub_self, mul_zero]
    have hsum_int : ∀ s : Finset ℕ, (∀ m ∈ s, 1 ≤ m) →
        ∃ w : ℤ, (w : ℚ) = ∑ m ∈ s,
          if 2 * m ≤ k + 1 then ((k + 1).factorial : ℚ) ^ 2 * (Fe (k + 1) m - Fe k m) else 0 := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => exact ⟨0, by simp⟩
      | cons a s ha ihs =>
        obtain ⟨ws, hws⟩ := ihs fun m hm => hs m (Finset.mem_cons_of_mem hm)
        by_cases h2a : 2 * a ≤ k + 1
        · obtain ⟨wa, hwa⟩ := Fe_diff_mul_fac_sq_int (n := k + 1) (m := a)
            (hs a (Finset.mem_cons_self a s)) h2a
          refine ⟨wa + ws, ?_⟩
          rw [Finset.sum_cons, if_pos h2a, Int.cast_add, hwa, hws]
          simp
        · refine ⟨ws, ?_⟩
          rw [Finset.sum_cons, if_neg h2a, zero_add, hws]
    obtain ⟨w, hw⟩ := hsum_int (Finset.Icc 1 (k + 1)) (fun m hm => (Finset.mem_Icc.mp hm).1)
    refine ⟨((k + 1 : ℤ) ^ 2) * z₀ + w, ?_⟩
    have hfac : ((k + 1).factorial : ℚ) ^ 2 = ((k + 1 : ℚ) ^ 2) * (k.factorial : ℚ) ^ 2 := by
      rw [Nat.factorial_succ]; push_cast; ring
    push_cast
    rw [hz₀, hw, ← hdiff, hfac]
    ring

theorem alphaSeq_mem_int {l : ℕ} (hl : 1 ≤ l) : ∃ z : ℤ, (z : ℝ) = alphaSeq l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  obtain ⟨z, hz⟩ := alphaQ_int n
  refine ⟨z, ?_⟩
  rw [← dSeq_eq_eSeq n] at hz
  have hcast : (z : ℝ) = (((n.factorial : ℚ) ^ 2 * dSeq n : ℚ) : ℝ) := by
    rw [← hz]; simp
  rw [hcast]
  unfold alphaSeq dSeq bSeq
  simp only [Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_sum]
  have hFb_sum : ∑ k ∈ Finset.range (n + 1), (Fb n k : ℝ) =
      (∑ k ∈ Finset.Icc 1 (n + 1), cSeq (n + 1 - k) * cSeq (k - 1)) /
        ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; omega
    · intro k hk; refine ⟨k - 1, ?_, by simp only [Finset.mem_Icc] at hk; omega⟩
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Fb, if_pos hkn, cQ, cSeq, Nat.add_sub_cancel,
        show n + 1 - (k + 1) = n - k by omega]
      push_cast
      ring
  rw [hFb_sum]
  have h16 : (2 : ℝ) ^ (4 * n) = (4 : ℝ) ^ n * (4 : ℝ) ^ n := by
    rw [show 4 * n = 2 * n + 2 * n by omega, pow_add]
    have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    rw [h4]
  rw [h16]
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4n : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hf, h4n]

theorem crandallSum_mem_int (n : ℕ) : ∃ m : ℤ, crandallSum n = m := by
  unfold crandallSum
  split_ifs with h1
  · exact ⟨0, by simp⟩
  · suffices ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ j ∧ j ≤ n - 1) →
        ∃ m : ℤ, (∑ j ∈ s, alphaSeq j * alphaSeq (n - j)) = m by
      exact this (Finset.Icc 1 (n - 1)) (fun j hj => Finset.mem_Icc.mp hj)
    intro s hs
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp⟩
    | cons a s ha ih =>
      obtain ⟨m₀, hm₀⟩ := ih fun j hj => hs j (Finset.mem_cons_of_mem hj)
      have ha_b := hs a (Finset.mem_cons_self a s)
      obtain ⟨z₁, hz₁⟩ := alphaSeq_mem_int ha_b.1
      obtain ⟨z₂, hz₂⟩ := alphaSeq_mem_int (by omega : 1 ≤ n - a)
      refine ⟨z₁ * z₂ + m₀, ?_⟩
      rw [Finset.sum_cons, ← hz₁, ← hz₂, hm₀]
      push_cast
      ring

end OMA.A262961Alg

namespace OMA.A262961Bessel

open Real Complex Set MeasureTheory Filter Topology Finset
open scoped BigOperators ENNReal
open OMA.S_oeis_a262961

noncomputable def I0C (z : ℂ) : ℂ :=
  ∑' k : ℕ, (z / 2) ^ (2 * k) / ((k.factorial : ℂ) ^ 2)

noncomputable def K0C (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (Real.cosh u : ℂ))

noncomputable def St (z : ℂ) : ℂ :=
  (2 * z / ((Real.pi : ℂ) * Complex.I)) *
    ∫ t in Set.Ioi (0 : ℝ), ((besselK0 t ^ 2 : ℝ) : ℂ) / ((t : ℂ) ^ 2 - z ^ 2)

noncomputable def cSeq (j : ℕ) : ℝ :=
  ((2 * j).factorial : ℝ) ^ 3 / (j.factorial : ℝ) ^ 4

-- ### Section 1: Elementary helpers

private lemma tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop :=
  tendsto_atTop_mono (fun u => by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)])
    (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)

private lemma tendsto_inv_neg_log_zero : Tendsto (fun ε : ℝ => (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

private lemma stronglyMeasurable_besselK0 : StronglyMeasurable besselK0 :=
  StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => Real.exp (-p.1 * Real.cosh p.2)) (by fun_prop)

private lemma besselK0_nonneg (t : ℝ) : 0 ≤ besselK0 t := integral_nonneg fun _ => (Real.exp_pos _).le

private lemma integral_exp_neg_mul_exp (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u => c * Real.exp u * Real.exp (-c * Real.exp u)) (Ioi a) ∧
    ∫ u in Ioi a, c * Real.exp u * Real.exp (-c * Real.exp u) = Real.exp (-c * Real.exp a) := by
  have hd : ∀ u ∈ Ici a, HasDerivAt (fun x => -Real.exp (-c * Real.exp x))
      (c * Real.exp u * Real.exp (-c * Real.exp u)) u := fun u _ =>
    ((((Real.hasDerivAt_exp u).const_mul (-c)).exp).neg).congr_deriv (by ring)
  have ht : Tendsto (fun x => -Real.exp (-c * Real.exp x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (r := -c) (by linarith) Real.tendsto_exp_atTop)).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => by positivity) ht
  exact ⟨hi, by simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht⟩

private lemma integral_sinh_mul_exp_neg_mul_cosh {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    IntegrableOn (fun u => c * Real.sinh u * Real.exp (-c * Real.cosh u)) (Ioi a) ∧
    ∫ u in Ioi a, c * Real.sinh u * Real.exp (-c * Real.cosh u) = Real.exp (-c * Real.cosh a) := by
  have hd : ∀ u ∈ Ici a, HasDerivAt (fun x => -Real.exp (-c * Real.cosh x))
      (c * Real.sinh u * Real.exp (-c * Real.cosh u)) u := fun u _ =>
    ((((Real.hasDerivAt_cosh u).const_mul (-c)).exp).neg).congr_deriv (by ring)
  have ht : Tendsto (fun x => -Real.exp (-c * Real.cosh x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (r := -c) (by linarith) tendsto_cosh_atTop)).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd
    (fun u hu => mul_nonneg (mul_nonneg hc.le (Real.sinh_nonneg_iff.mpr (ha.trans (le_of_lt hu)))) (Real.exp_pos _).le) ht
  exact ⟨hi, by simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht⟩

private lemma integral_cos_pow_even (j : ℕ) :
    ∫ θ in (0 : ℝ)..π / 2, Real.cos θ ^ (2 * j) =
      (π / 2) * ((2 * j).factorial : ℝ) / ((4 : ℝ) ^ j * (j.factorial : ℝ) ^ 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, integral_cos_pow, ih]
    simp only [Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero _), mul_zero]
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma integral_inv_cosh_pow (j : ℕ) :
    ∫ a in Ioi (0 : ℝ), (Real.cosh a ^ (2 * j + 1))⁻¹ =
      (π / 2) * ((2 * j).factorial : ℝ) / ((4 : ℝ) ^ j * (j.factorial : ℝ) ^ 2) := by
  let ψ : ℝ → ℝ := fun a => Real.arctan (Real.sinh a)
  have hd : ∀ a ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (Real.cosh a)⁻¹ (Ioi 0) a := fun a _ => by
    have h1 : HasDerivAt ψ (1 / (1 + Real.sinh a ^ 2) * Real.cosh a) a :=
      (Real.hasDerivAt_arctan (Real.sinh a)).comp a (Real.hasDerivAt_sinh a)
    have hp : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
    exact (h1.congr_deriv (by rw [show 1 + Real.sinh a ^ 2 = Real.cosh a ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq a]]; field_simp)).hasDerivWithinAt
  have himg : ψ '' Ioi (0 : ℝ) = Ioo 0 (π / 2) := by
    ext y; exact ⟨fun ⟨_, ha, h⟩ => h ▸ ⟨Real.arctan_zero ▸ Real.arctan_strictMono (Real.sinh_pos_iff.mpr ha),
      Real.arctan_lt_pi_div_two _⟩, fun ⟨h0, h1⟩ => ⟨Real.arsinh (Real.tan y),
      Real.sinh_pos_iff.mp (by rw [Real.sinh_arsinh]; exact Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1),
      by simp only [ψ, Real.sinh_arsinh]; exact Real.arctan_tan (by linarith) h1⟩⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    (fun _ _ _ _ h => Real.sinh_injective (Real.arctan_injective h)) (fun θ => Real.cos θ ^ (2 * j))
  rw [himg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
    integral_cos_pow_even] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  have hc := Real.cosh_pos a
  have hcos : Real.cos (ψ a) = (Real.cosh a)⁻¹ := by
    simp only [ψ, Real.cos_arctan, show 1 + Real.sinh a ^ 2 = Real.cosh a ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq a], Real.sqrt_sq hc.le, one_div]
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hc), hcos, inv_pow, ← mul_inv, mul_comm (Real.cosh a), ← pow_succ]

private lemma lintegral_pow_mul_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ n * Real.exp (-c * t)) =
      ENNReal.ofReal ((n.factorial : ℝ) / c ^ (n + 1)) := by
  have hgam : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ n = (n.factorial : ℝ) := by
    have h := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
    rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
    exact (setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [Real.rpow_natCast]).symm.trans h.symm
  have hgi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Ioi 0) :=
    (Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)).congr_fun
      (fun x _ => by simp [Real.rpow_natCast]) measurableSet_Ioi
  have hl : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ n) = ENNReal.ofReal (n.factorial : ℝ) := by
    rw [← hgam, ofReal_integral_eq_lintegral_ofReal hgi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt hx) _))]
  have himg : (fun t : ℝ => c * t) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext x; exact ⟨fun ⟨_, ht, h⟩ => h ▸ mul_pos hc ht, fun hx => ⟨x / c, div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩⟩
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (fun t _ => ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt)
    (fun _ _ _ _ h => mul_left_cancel₀ hc.ne' h) (fun x => ENNReal.ofReal (Real.exp (-x) * x ^ n))
  rw [himg, hl] at hcov
  have hscale : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal |c * 1| * ENNReal.ofReal (Real.exp (-(c * t)) * (c * t) ^ n)) =
      ENNReal.ofReal (c ^ (n + 1)) * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ n * Real.exp (-c * t)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [mul_one, abs_of_pos hc, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (pow_nonneg hc.le _)]
    congr 1; rw [mul_pow, pow_succ, neg_mul]; ring
  rw [hscale] at hcov
  have hne : ENNReal.ofReal (c ^ (n + 1)) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hc _)).ne'
  refine (ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).mp ?_
  rw [← hcov, ← ENNReal.ofReal_mul (pow_nonneg hc.le _), mul_div_cancel₀ _ (pow_ne_zero _ hc.ne')]

private lemma integral_Ioi_of_hasDerivAt_of_tendsto_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : E}
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t) (hint : IntegrableOn f' (Ioi 0))
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    ∫ t in Ioi (0 : ℝ), f' t = b - a := by
  have hlim1 : Tendsto (fun ε : ℝ => ∫ t in Ioi ε, f' t) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), f' t)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence (fun t => ‖f' t‖)
      (F := fun ε t => (Ioi ε).indicator f' t) (f := f') (l := 𝓝[>] (0 : ℝ)) (μ := volume.restrict (Ioi 0))
      (eventually_of_mem self_mem_nhdsWithin fun _ _ => hint.aestronglyMeasurable.indicator measurableSet_Ioi)
      (eventually_of_mem self_mem_nhdsWithin fun ε _ => ae_of_all _ fun t => by by_cases ht : t ∈ Ioi ε <;> simp [ht])
      hint.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        refine tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT ht] with ε hε; simp [indicator_of_mem (Set.mem_Ioi.mpr hε.2)]))
    refine hdom.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε => ?_)
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (le_of_lt hε))]
  have hlim2 : Tendsto (fun ε : ℝ => ∫ t in Ioi ε, f' t) (𝓝[>] 0) (𝓝 (b - a)) :=
    (tendsto_const_nhds.sub ha).congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε =>
      (integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hderiv t (Set.mem_Ioi.mpr (lt_of_lt_of_le hε ht)))
        (hint.mono_set (Set.Ioi_subset_Ioi (le_of_lt hε))) hb).symm)
  exact tendsto_nhds_unique hlim1 hlim2

private lemma is_const_of_hasDerivAt_zero_of_convex {s : Set ℂ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) {f : ℂ → ℂ} (hf : ∀ z ∈ s, HasDerivAt f 0 z)
    {z w : ℂ} (hz : z ∈ s) (hw : w ∈ s) : f z = f w :=
  hs_conv.is_const_of_fderivWithin_eq_zero (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [fderivWithin_of_isOpen hs_open hx, (hf x hx).hasFDerivAt.fderiv]; simp) hz hw

-- ### Section 2: `K0C` basic bounds, `K0C_ofReal`, and exact `K_0^2` moments

private lemma one_le_sinh_of_one_le {u : ℝ} (hu : 1 ≤ u) : 1 ≤ Real.sinh u := by
  have h1 : 1 ≤ Real.sinh 1 := by
    rw [Real.sinh_eq]
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he' : Real.exp (-1) < 0.5 := by rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith
  exact h1.trans (Real.sinh_le_sinh.mpr hu)

private lemma integrableOn_exp_neg_mul_cosh {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => Real.exp (-x * Real.cosh u)) (Ioi 0) := by
  refine ((integral_exp_neg_mul_exp 0 (by linarith : 0 < x / 2)).1.const_mul (2 / x)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcosh : Real.exp u / 2 ≤ Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  have hexp : Real.exp (-x * Real.cosh u) ≤ Real.exp (-(x / 2) * Real.exp u) := Real.exp_le_exp.mpr (by nlinarith)
  have heu : 1 ≤ Real.exp u := Real.one_le_exp (le_of_lt hu)
  rw [show 2 / x * ((x / 2) * Real.exp u * Real.exp (-(x / 2) * Real.exp u)) =
    Real.exp u * Real.exp (-(x / 2) * Real.exp u) by field_simp]
  nlinarith [Real.exp_pos (-(x / 2) * Real.exp u)]

theorem K0C_ofReal {t : ℝ} (ht : 0 < t) : K0C (t : ℂ) = (besselK0 t : ℂ) := by
  simp only [K0C, besselK0]
  have h := Complex.ofRealCLM.integral_comp_comm (μ := volume.restrict (Ioi (0 : ℝ)))
    (integrableOn_exp_neg_mul_cosh ht)
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg] using h

theorem K0C_norm_le {z : ℂ} (hz : 0 < z.re) :
    ‖K0C z‖ ≤ Real.exp (-z.re) * (1 + Real.log (1 + 2 / z.re)) + Real.exp (-z.re) / z.re := by
  have hint := integrableOn_exp_neg_mul_cosh hz
  have hnorm : ‖K0C z‖ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-z.re * Real.cosh u) :=
    (norm_integral_le_integral_norm _).trans_eq <| setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hsplit : (∫ u in Ioi (0 : ℝ), Real.exp (-z.re * Real.cosh u)) =
      (∫ u in Ioc (0 : ℝ) 1, Real.exp (-z.re * Real.cosh u)) +
      (∫ u in Ioi (1 : ℝ), Real.exp (-z.re * Real.cosh u)) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hp1 : ∫ u in Ioc (0 : ℝ) 1, Real.exp (-z.re * Real.cosh u) ≤ Real.exp (-z.re) :=
    (setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (C := Real.exp (-z.re)) (by simp)) measurableSet_Ioc fun u _ =>
        Real.exp_le_exp.mpr (by nlinarith [Real.one_le_cosh u])).trans_eq (by simp)
  have hp2 : ∫ u in Ioi (1 : ℝ), Real.exp (-z.re * Real.cosh u) ≤ Real.exp (-z.re) / z.re := by
    obtain ⟨hsi, hval⟩ := integral_sinh_mul_exp_neg_mul_cosh zero_le_one hz
    have hle := setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi zero_le_one)) (hsi.const_mul z.re⁻¹)
      measurableSet_Ioi fun u hu => by
        rw [show z.re⁻¹ * (z.re * Real.sinh u * Real.exp (-z.re * Real.cosh u)) =
          Real.sinh u * Real.exp (-z.re * Real.cosh u) by field_simp [hz.ne']]
        nlinarith [one_le_sinh_of_one_le (le_of_lt hu), Real.exp_pos (-z.re * Real.cosh u)]
    rw [integral_const_mul, hval, inv_mul_eq_div] at hle
    exact hle.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [Real.one_le_cosh 1])) hz.le)
  have hlog : 0 ≤ Real.log (1 + 2 / z.re) := Real.log_nonneg (by linarith [div_pos zero_lt_two hz])
  nlinarith [Real.exp_pos (-z.re)]

private lemma lintegral_even_eq_two_mul_Ioi {f : ℝ → ℝ≥0∞} (heven : ∀ x, f (-x) = f x) :
    ∫⁻ x : ℝ, f x = 2 * ∫⁻ x in Ioi (0 : ℝ), f x := by
  have h1 : (∫⁻ x : ℝ, f x) = (∫⁻ x in Iio (0 : ℝ), f x) + ∫⁻ x in Ioi (0 : ℝ), f x := by
    have hun : (∫⁻ x in Iio (0 : ℝ) ∪ Ioi 0, f x) = (∫⁻ x in Iio (0 : ℝ), f x) + ∫⁻ x in Ioi (0 : ℝ), f x :=
      lintegral_union measurableSet_Ioi (disjoint_left.mpr fun _ h1 h2 => lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2))
    rw [← hun, show Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_iff_lt_or_gt.symm]
    have hae : (({0} : Set ℝ)ᶜ : Set ℝ) =ᵐ[volume] univ := by
      rw [Set.compl_eq_univ_sdiff]
      exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))
    rw [setLIntegral_congr hae, Measure.restrict_univ]
  have h2 : ∫⁻ x in Iio (0 : ℝ), f x = ∫⁻ x in Ioi (0 : ℝ), f x := by
    have hmp := lintegral_neg_eq_self (μ := volume) (f := (Ioi (0 : ℝ)).indicator f)
    rw [lintegral_indicator measurableSet_Ioi] at hmp
    rw [← hmp, ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun x => ?_
    by_cases hx : x < 0
    · simp [hx, show 0 < -x by linarith, heven]
    · simp [hx, show ¬ (0 : ℝ) < -x by linarith]
  rw [h1, h2, two_mul]

private lemma lintegral_besselK0_sq_mul_pow (j : ℕ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (besselK0 t ^ 2 * t ^ (2 * j)) =
      ENNReal.ofReal (π ^ 2 * cSeq j / (4 : ℝ) ^ (3 * j + 1)) := by
  have hK : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (besselK0 t) = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * Real.cosh u)) :=
    fun t ht => ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_cosh ht)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have hstep1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (besselK0 t ^ 2 * t ^ (2 * j)) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (2 * j) * Real.exp (-t * (Real.cosh u + Real.cosh v))) := by
    have h1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (besselK0 t ^ 2 * t ^ (2 * j)) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (2 * j) * Real.exp (-t * (Real.cosh u + Real.cosh v))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 ≤ t ^ (2 * j) := pow_nonneg (le_of_lt ht) _
      rw [sq, ENNReal.ofReal_mul (mul_nonneg (besselK0_nonneg t) (besselK0_nonneg t)),
        ENNReal.ofReal_mul (besselK0_nonneg t), hK t ht, mul_comm _ (ENNReal.ofReal (t ^ (2 * j))),
        ← mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hfin : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * j)) *
          ENNReal.ofReal (Real.exp (-t * Real.cosh u))) ≠ ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hK t ht]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      rw [← lintegral_const_mul' _ _ hfin]
      calc _ = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * j)) *
              ENNReal.ofReal (Real.exp (-t * Real.cosh u)) * ENNReal.ofReal (Real.exp (-t * Real.cosh v)) :=
            lintegral_congr fun _ => (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
        _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * j)) *
              ENNReal.ofReal (Real.exp (-t * Real.cosh u)) * ENNReal.ofReal (Real.exp (-t * Real.cosh v)) :=
            lintegral_lintegral_swap (by fun_prop)
        _ = _ := lintegral_congr fun u => lintegral_congr fun v => by
            rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul (mul_nonneg ht0 (Real.exp_pos _).le),
              mul_assoc, ← Real.exp_add]; congr 1; congr 1; congr 1; ring
    rw [h1, lintegral_lintegral_swap (Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (p.1.1 ^ (2 * j) * Real.exp (-p.1.1 * (Real.cosh p.1.2 + Real.cosh p.2))))
      (by fun_prop)).aemeasurable]
    exact lintegral_congr fun _ => lintegral_lintegral_swap (by fun_prop)
  let g : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (((2 * j).factorial : ℝ) / (Real.cosh p.1 + Real.cosh p.2) ^ (2 * j + 1))
  have hinner : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (besselK0 t ^ 2 * t ^ (2 * j)) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), g (u, v) := by
    rw [hstep1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ =>
      setLIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    have hc : 0 < Real.cosh u + Real.cosh v := add_pos (Real.cosh_pos u) (Real.cosh_pos v)
    rw [show (fun t : ℝ => ENNReal.ofReal (t ^ (2 * j) * Real.exp (-t * (Real.cosh u + Real.cosh v)))) =
      (fun t => ENNReal.ofReal (t ^ (2 * j) * Real.exp (-(Real.cosh u + Real.cosh v) * t))) by
        ext t; congr 3; ring, lintegral_pow_mul_exp_neg (2 * j) hc]
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((Real.cosh x ^ (2 * j + 1))⁻¹)
  have hf_meas : Measurable f := by fun_prop
  have hfull1 : ∫⁻ p : ℝ × ℝ, g p = 4 * ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), g (u, v) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop : Measurable g).aemeasurable,
      lintegral_even_eq_two_mul_Ioi (fun u => lintegral_congr fun v => by simp [g, Real.cosh_neg])]
    have h2 : ∀ u, (∫⁻ v : ℝ, g (u, v)) = 2 * ∫⁻ v in Ioi (0 : ℝ), g (u, v) := fun u =>
      lintegral_even_eq_two_mul_Ioi (fun v => by simp [g, Real.cosh_neg])
    simp_rw [h2, lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
    rw [← mul_assoc]; norm_num
  have hfull2 : ∫⁻ p : ℝ × ℝ, g p =
      4 * (ENNReal.ofReal (((2 * j).factorial : ℝ) / (4 : ℝ) ^ j) *
        ((∫⁻ a in Ioi (0 : ℝ), f a) * (∫⁻ b in Ioi (0 : ℝ), f b))) := by
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL_apply : ∀ a b : ℝ, L (a, b) = (a + b, a - b) := fun _ _ => rfl
    have hL_img : L '' univ = univ := eq_univ_iff_forall.mpr fun ⟨u, v⟩ =>
      ⟨((u + v) / 2, (u - v) / 2), mem_univ _, by rw [hL_apply]; ext <;> ring⟩
    have hL_det : |L.toLinearMap.det| = 2 := by
      let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
      have : L.toLinearMap.det = -2 := by
        rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
        simp [b, L, LinearMap.toMatrix_apply, LinearEquiv.finTwoArrow]; norm_num
      rw [this]; norm_num
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
      (fun _ _ => L.hasFDerivAt.hasFDerivWithinAt)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by
        rw [hL_apply, hL_apply, Prod.mk.injEq] at h; ext <;> linarith) g
    rw [hL_img, Measure.restrict_univ] at hcov
    rw [hcov, Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
    have hpt : ∀ a b : ℝ, ENNReal.ofReal |L.toLinearMap.det| * g (L (a, b)) =
        ENNReal.ofReal (((2 * j).factorial : ℝ) / (4 : ℝ) ^ j) * (f a * f b) := fun a b => by
      rw [hL_det, hL_apply]
      have hcosh : Real.cosh (a + b) + Real.cosh (a - b) = 2 * Real.cosh a * Real.cosh b := by
        rw [Real.cosh_add, Real.cosh_sub]; ring
      simp only [g, f, hcosh]
      rw [← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (Real.cosh a ^ (2 * j + 1))⁻¹),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 * j).factorial : ℝ) / (4 : ℝ) ^ j)]
      congr 1
      have hpow : (2 : ℝ) ^ (2 * j + 1) = 2 * (4 : ℝ) ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
      rw [mul_pow, mul_pow, hpow]; field_simp
    simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hprod_f : (∫⁻ a : ℝ, ∫⁻ b : ℝ, f a * f b) = (∫⁻ a : ℝ, f a) * (∫⁻ b : ℝ, f b) := by
      simp_rw [lintegral_const_mul _ hf_meas]
      exact lintegral_mul_const _ hf_meas
    rw [hprod_f, lintegral_even_eq_two_mul_Ioi (fun x => by simp only [f, Real.cosh_neg])]
    ring
  have hf_int : IntegrableOn (fun a : ℝ => (Real.cosh a ^ (2 * j + 1))⁻¹) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul 2).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : Real.cosh a ≤ Real.cosh a ^ (2 * j + 1) := by
      simpa using pow_le_pow_right₀ (Real.one_le_cosh a) (show 1 ≤ 2 * j + 1 by omega)
    have h2 : (Real.cosh a)⁻¹ ≤ 2 * Real.exp (-1 * a) := by
      rw [neg_one_mul, Real.exp_neg, inv_le_comm₀ (Real.cosh_pos a) (by positivity)]
      have hcosh : Real.exp a / 2 ≤ Real.cosh a := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-a)]
      calc (2 * (Real.exp a)⁻¹)⁻¹ = Real.exp a / 2 := by field_simp
        _ ≤ Real.cosh a := hcosh
    exact (inv_anti₀ (Real.cosh_pos a) hpow).trans h2
  have hf_val : ∫⁻ a in Ioi (0 : ℝ), f a =
      ENNReal.ofReal ((π / 2) * ((2 * j).factorial : ℝ) / ((4 : ℝ) ^ j * (j.factorial : ℝ) ^ 2)) := by
    rw [← integral_inv_cosh_pow j, ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ => by positivity)]
  have hmul4 : (4 : ℝ≥0∞) * (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), g (u, v)) =
      4 * ENNReal.ofReal (π ^ 2 * cSeq j / (4 : ℝ) ^ (3 * j + 1)) := by
    rw [← hfull1, hfull2, hf_val, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; unfold cSeq
    have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    rw [show (4 : ℝ) ^ (3 * j + 1) = 4 * (4 : ℝ) ^ j * (4 : ℝ) ^ j * (4 : ℝ) ^ j by
      rw [pow_succ, show 3 * j = j + j + j by ring, pow_add, pow_add]; ring]
    field_simp; ring
  rw [hinner]
  exact (ENNReal.mul_right_inj (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp)).mp hmul4

theorem integral_besselK0_sq_mul_pow (j : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), besselK0 t ^ 2 * t ^ (2 * j) =
      Real.pi ^ 2 * cSeq j / (4 : ℝ) ^ (3 * j + 1) := by
  have hl := lintegral_besselK0_sq_mul_pow j
  have hint : IntegrableOn (fun t => besselK0 t ^ 2 * t ^ (2 * j)) (Ioi 0) :=
    ⟨((stronglyMeasurable_besselK0.pow 2).mul (continuous_pow (2 * j)).stronglyMeasurable).aestronglyMeasurable,
      by rw [HasFiniteIntegral, show (∫⁻ t in Ioi (0 : ℝ), ‖besselK0 t ^ 2 * t ^ (2 * j)‖ₑ) = _ from
          setLIntegral_congr_fun measurableSet_Ioi fun t ht =>
            Real.enorm_eq_ofReal (mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt ht) _)), hl]
         exact ENNReal.ofReal_lt_top⟩
  have hboch := ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt ht) _))
  rw [hl] at hboch
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt ht) _))
    (by unfold cSeq; positivity)).mp hboch

private lemma integrableOn_besselK0_sq : IntegrableOn (fun t : ℝ => besselK0 t ^ 2) (Ioi 0) :=
  ⟨(stronglyMeasurable_besselK0.pow 2).aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (∫⁻ t in Ioi (0 : ℝ), ‖besselK0 t ^ 2‖ₑ) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (besselK0 t ^ 2 * t ^ (2 * 0)) from
      setLIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp [Real.enorm_eq_ofReal (sq_nonneg _)],
      lintegral_besselK0_sq_mul_pow 0]
    exact ENNReal.ofReal_lt_top⟩

-- ### Section 3: `I0C` properties, derivatives, and ODE

private lemma two_mul_factorial_le (k : ℕ) : (2 * k).factorial ≤ 4 ^ k * k.factorial ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ,
      Nat.factorial_succ, mul_pow]
    calc (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial)
        = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by ring
      _ ≤ 4 * (k + 1) ^ 2 * (4 ^ k * k.factorial ^ 2) := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

private lemma summable_I0C_real_bound (R : ℝ) :
    Summable (fun k : ℕ => (|R| / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) := by
  have h2 : Summable (fun k : ℕ => |R| ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial |R|).comp_injective (fun _ _ h => by omega)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h2
  rw [div_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num, div_div]
  have hfac : ((2 * k).factorial : ℝ) ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := by
    exact_mod_cast two_mul_factorial_le k
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg R) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac

theorem I0C_norm_le (z : ℂ) : ‖I0C z‖ ≤ Real.exp ‖z‖ := by
  have hs : Summable (fun k : ℕ => ‖(z / 2) ^ (2 * k) / ((k.factorial : ℂ) ^ 2)‖) :=
    (summable_I0C_real_bound ‖z‖).congr fun k => by simp [abs_of_nonneg (norm_nonneg z)]
  calc ‖I0C z‖ ≤ ∑' k : ℕ, ‖(z / 2) ^ (2 * k) / ((k.factorial : ℂ) ^ 2)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, ‖z‖ ^ (2 * k) / ((2 * k).factorial : ℝ) :=
        Summable.tsum_le_tsum (fun k => by
          simp only [norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
          have hpow : (‖z‖ / 2) ^ (2 * k) = ‖z‖ ^ (2 * k) / (4 : ℝ) ^ k := by
            rw [div_pow, pow_mul (2 : ℝ)]; norm_num
          rw [hpow, div_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast two_mul_factorial_le k))
          hs ((Real.summable_pow_div_factorial ‖z‖).comp_injective (fun _ _ h => by omega))
    _ ≤ ∑' n : ℕ, ‖z‖ ^ n / (n.factorial : ℝ) :=
        tsum_comp_le_tsum_of_inj (Real.summable_pow_div_factorial ‖z‖) (fun _ => by positivity) (fun _ _ h => by omega)
    _ = Real.exp ‖z‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem I0C_ofReal (t : ℝ) : I0C (t : ℂ) = (besselI0 t : ℂ) := by
  simp only [I0C, besselI0, Complex.ofReal_tsum]; exact tsum_congr fun k => by push_cast; rfl

private lemma I0C_zero : I0C 0 = 1 := by
  unfold I0C; rw [tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow (by omega : 2 * k ≠ 0)]

private noncomputable def I0C_d1 (z : ℂ) : ℂ :=
  ∑' k : ℕ, (z / 2) ^ (2 * k + 1) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))

private noncomputable def I0C_d2 (z : ℂ) : ℂ :=
  ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) / 2) * (z / 2) ^ (2 * k) /
    ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))

private lemma I0C_d1_term_le {w : ℂ} {R : ℝ} (hR : 0 ≤ R) (hw : ‖w‖ ≤ R) (k : ℕ) :
    ‖(w / 2) ^ (2 * k + 1) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))‖ ≤
      (R / 2) * ((|R| / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) := by
  simp only [norm_div, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, abs_of_nonneg hR]
  rw [pow_succ, mul_comm _ (‖w‖ / 2), mul_div_assoc]
  refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
  calc (‖w‖ / 2) ^ (2 * k) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
      ≤ (R / 2) ^ (2 * k) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ ≤ (R / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2) := by
        rw [sq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ k)) (by positivity))

private lemma I0C_d2_term_le {w : ℂ} {R : ℝ} (hR : 0 ≤ R) (hw : ‖w‖ ≤ R) (k : ℕ) :
    ‖(((2 * k + 1 : ℕ) : ℂ) / 2) * (w / 2) ^ (2 * k) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))‖ ≤
      (|R| / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2) := by
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast, abs_of_nonneg hR]
  rw [Nat.factorial_succ]; push_cast
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  calc ((2 * k + 1 : ℝ) / 2 * (‖w‖ / 2) ^ (2 * k)) / ((k.factorial : ℝ) * (((k : ℝ) + 1) * k.factorial))
      ≤ (((k : ℝ) + 1) * (R / 2) ^ (2 * k)) / ((k.factorial : ℝ) * (((k : ℝ) + 1) * k.factorial)) :=
        div_le_div_of_nonneg_right (mul_le_mul (by linarith)
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)) (by positivity)
    _ = (R / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2) := by rw [sq]; field_simp

private lemma I0C_d1_norm_le (z : ℂ) : ‖I0C_d1 z‖ ≤ Real.exp ‖z‖ := by
  have hs : Summable (fun k : ℕ => ‖(z / 2) ^ (2 * k + 1) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (I0C_d1_term_le (norm_nonneg z) le_rfl)
      ((summable_I0C_real_bound ‖z‖).mul_left (‖z‖ / 2))
  calc ‖I0C_d1 z‖ ≤ ∑' k : ℕ, ‖(z / 2) ^ (2 * k + 1) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, ‖z‖ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
        Summable.tsum_le_tsum (fun k => by
          simp only [norm_div, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
          rw [div_pow, div_div]
          have hfac : (2 * k + 1).factorial ≤ 2 ^ (2 * k + 1) * (k.factorial * (k + 1).factorial) := by
            rw [Nat.factorial_succ, pow_succ, pow_mul, show 2 ^ 2 = 4 by norm_num, Nat.factorial_succ]
            have h1 := two_mul_factorial_le k
            calc (2 * k + 1) * (2 * k).factorial ≤ (2 * (k + 1)) * (4 ^ k * k.factorial ^ 2) :=
                  Nat.mul_le_mul (by omega) h1
              _ = 4 ^ k * 2 * (k.factorial * ((k + 1) * k.factorial)) := by ring
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hfac))
          hs ((Real.summable_pow_div_factorial ‖z‖).comp_injective (fun _ _ h => by omega))
    _ ≤ ∑' n : ℕ, ‖z‖ ^ n / (n.factorial : ℝ) :=
        tsum_comp_le_tsum_of_inj (Real.summable_pow_div_factorial ‖z‖) (fun _ => by positivity) (fun _ _ h => by omega)
    _ = Real.exp ‖z‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma hasDerivAt_I0C (z : ℂ) : HasDerivAt I0C (I0C_d1 z) z := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  let g' : ℕ → ℂ → ℂ := fun k w => match k with
    | 0 => 0
    | k + 1 => (w / 2) ^ (2 * k + 1) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))
  let u : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | k + 1 => (R / 2) * ((|R| / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2))
  have hu : Summable u := (summable_nat_add_iff 1).mp ((summable_I0C_real_bound R).mul_left (R / 2))
  have hg : ∀ n w, w ∈ Metric.ball (0 : ℂ) R →
      HasDerivAt (fun x => (x / 2) ^ (2 * n) / ((n.factorial : ℂ) ^ 2)) (g' n w) w := fun n w _ => by
    cases n with
    | zero => simpa [g'] using hasDerivAt_const w (1 : ℂ)
    | succ k =>
      have h1 := ((hasDerivAt_pow (2 * (k + 1)) (w / 2)).comp w ((hasDerivAt_id' w).div_const 2)).div_const
        (((k + 1).factorial : ℂ) ^ 2)
      refine h1.congr_deriv ?_
      simp only [g', show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      rw [Nat.factorial_succ]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast; field_simp
  have hg' : ∀ n w, w ∈ Metric.ball (0 : ℂ) R → ‖g' n w‖ ≤ u n := fun n w hw => by
    cases n with
    | zero => simp [g', u]
    | succ k =>
      exact I0C_d1_term_le hR.le (by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le) k
  have h0 : Summable (fun n : ℕ => ((0 : ℂ) / 2) ^ (2 * n) / ((n.factorial : ℂ) ^ 2)) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp only [Finset.mem_singleton] at hn; simp [zero_pow (by omega : 2 * n ≠ 0)]
  have hd := hasDerivAt_tsum_of_isPreconnected (y := z) hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg hg' (Metric.mem_ball_self hR) h0
    (by simp [R, Metric.mem_ball, dist_zero_right])
  refine hd.congr_deriv ?_
  rw [Summable.tsum_eq_zero_add (Summable.of_norm_bounded hu fun n =>
    hg' n z (by simp [R, Metric.mem_ball, dist_zero_right]))]
  simp [g', I0C_d1]

theorem differentiable_I0C : Differentiable ℂ I0C := fun z => (hasDerivAt_I0C z).differentiableAt

private lemma deriv_I0C_eq : deriv I0C = I0C_d1 := funext fun z => (hasDerivAt_I0C z).deriv

private lemma hasDerivAt_I0C_d1 (z : ℂ) : HasDerivAt I0C_d1 (I0C_d2 z) z := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  exact hasDerivAt_tsum_of_isPreconnected (y := z)
    (g := fun k w => (w / 2) ^ (2 * k + 1) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ)))
    (g' := fun k w => (((2 * k + 1 : ℕ) : ℂ) / 2) * (w / 2) ^ (2 * k) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ)))
    (summable_I0C_real_bound R) Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun k w _ => (((hasDerivAt_pow (2 * k + 1) (w / 2)).comp w ((hasDerivAt_id' w).div_const 2)).div_const
      ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))).congr_deriv (by simp only [Nat.add_sub_cancel]; ring))
    (fun k w hw => I0C_d2_term_le hR.le (by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le) k)
    (Metric.mem_ball_self hR) (by simp [zero_pow (Nat.succ_ne_zero _)])
    (by simp [R, Metric.mem_ball, dist_zero_right])

private lemma deriv_deriv_I0C_eq : deriv (deriv I0C) = I0C_d2 := by
  rw [deriv_I0C_eq]; exact funext fun z => (hasDerivAt_I0C_d1 z).deriv

private lemma I0C_ode (z : ℂ) : z * deriv (deriv I0C) z + deriv I0C z - z * I0C z = 0 := by
  rw [deriv_deriv_I0C_eq, deriv_I0C_eq]
  have hs1 : Summable (fun k : ℕ => (z / 2) ^ (2 * k + 1) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))) :=
    Summable.of_norm_bounded ((summable_I0C_real_bound ‖z‖).mul_left (‖z‖ / 2)) (I0C_d1_term_le (norm_nonneg z) le_rfl)
  have hs2 : Summable (fun k : ℕ => (((2 * k + 1 : ℕ) : ℂ) / 2) * (z / 2) ^ (2 * k) /
      ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))) :=
    Summable.of_norm_bounded (summable_I0C_real_bound ‖z‖) (I0C_d2_term_le (norm_nonneg z) le_rfl)
  unfold I0C_d2 I0C_d1 I0C
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hs2.mul_left z) hs1]
  suffices h : ∀ k : ℕ,
      z * ((((2 * k + 1 : ℕ) : ℂ) / 2) * (z / 2) ^ (2 * k) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))) +
        (z / 2) ^ (2 * k + 1) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ)) =
      z * ((z / 2) ^ (2 * k) / ((k.factorial : ℂ) ^ 2)) by simp_rw [h, sub_self]
  intro k; rw [Nat.factorial_succ, pow_succ]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast; field_simp; ring

-- ### Section 4: `K0C` derivatives, ODE, sharp bounds, and Wronskian

private lemma integrableOn_cosh_pow_mul_exp {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun u : ℝ => Real.cosh u ^ k * Real.exp (-x * Real.cosh u)) (Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_cosh (by linarith : 0 < x / 2)).const_mul
    ((k.factorial : ℝ) / (x / 2) ^ k)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.cosh_pos u).le _) (Real.exp_pos _).le)]
  have h1 := Real.pow_div_factorial_le_exp ((x / 2) * Real.cosh u) (by positivity) k
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h1
  have hx2 : (0 : ℝ) < (x / 2) ^ k := by positivity
  have h2 : Real.cosh u ^ k ≤ (k.factorial : ℝ) / (x / 2) ^ k * Real.exp ((x / 2) * Real.cosh u) := by
    calc Real.cosh u ^ k = ((x / 2) ^ k * Real.cosh u ^ k) / (x / 2) ^ k := by field_simp
      _ ≤ (Real.exp ((x / 2) * Real.cosh u) * k.factorial) / (x / 2) ^ k := div_le_div_of_nonneg_right h1 hx2.le
      _ = _ := by ring
  calc Real.cosh u ^ k * Real.exp (-x * Real.cosh u)
      ≤ ((k.factorial : ℝ) / (x / 2) ^ k * Real.exp ((x / 2) * Real.cosh u)) * Real.exp (-x * Real.cosh u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) / (x / 2) ^ k * Real.exp (-(x / 2) * Real.cosh u) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private noncomputable def K0C_d (k : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (-1 : ℂ) ^ k * (Real.cosh u : ℂ) ^ k * Complex.exp (-z * (Real.cosh u : ℂ))

private lemma K0C_d_zero : K0C_d 0 = K0C := funext fun _ => by simp [K0C_d, K0C]

private lemma integrableOn_K0C_d_integrand (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => (-1 : ℂ) ^ k * (Real.cosh u : ℂ) ^ k *
      Complex.exp (-z * (Real.cosh u : ℂ))) (Ioi 0) :=
  (integrableOn_cosh_pow_mul_exp hz k).mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos u).le, Complex.norm_exp]; simp [Complex.mul_re])

private lemma hasDerivAt_K0C_d (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (K0C_d k) (K0C_d (k + 1) z) z :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w u => (-1 : ℂ) ^ k * (Real.cosh u : ℂ) ^ k * Complex.exp (-w * (Real.cosh u : ℂ)))
    (F' := fun w u => (-1 : ℂ) ^ (k + 1) * (Real.cosh u : ℂ) ^ (k + 1) * Complex.exp (-w * (Real.cosh u : ℂ)))
    (bound := fun u => Real.cosh u ^ (k + 1) * Real.exp (-(z.re / 2) * Real.cosh u))
    (Metric.ball_mem_nhds z (by linarith : 0 < z.re / 2))
    (Filter.Eventually.of_forall fun _ => by fun_prop)
    (integrableOn_K0C_d_integrand k hz) (by fun_prop)
    (ae_of_all _ fun u w hw => by
      have hdist : ‖w - z‖ < z.re / 2 := by
        have h := Metric.mem_ball.mp hw; rwa [dist_eq_norm] at h
      have hre : |w.re - z.re| ≤ ‖w - z‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
      have hw_re : z.re / 2 < w.re := by linarith [(abs_lt.mp (lt_of_le_of_lt hre hdist)).1]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos u).le, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos u])) (by positivity))
    (integrableOn_cosh_pow_mul_exp (by linarith) (k + 1))
    (ae_of_all _ fun u w _ => by
      have ha : HasDerivAt (fun x : ℂ => -x * (Real.cosh u : ℂ)) (-(Real.cosh u : ℂ)) w := by
        simpa using ((hasDerivAt_id' w).neg).mul_const (Real.cosh u : ℂ)
      exact (((Complex.hasDerivAt_exp _).comp w ha).const_mul _).congr_deriv (by rw [pow_succ, pow_succ]; ring))).2

theorem differentiableOn_K0C : DifferentiableOn ℂ K0C {z : ℂ | 0 < z.re} := fun _ hz =>
  (K0C_d_zero ▸ hasDerivAt_K0C_d 0 hz).differentiableAt.differentiableWithinAt

private lemma hasDerivAt_K0C {z : ℂ} (hz : 0 < z.re) : HasDerivAt K0C (K0C_d 1 z) z :=
  K0C_d_zero ▸ hasDerivAt_K0C_d 0 hz

private lemma deriv_K0C_eq_on {z : ℂ} (hz : 0 < z.re) : deriv K0C z = K0C_d 1 z :=
  (hasDerivAt_K0C hz).deriv

private lemma hasDerivAt_deriv_K0C {z : ℂ} (hz : 0 < z.re) : HasDerivAt (deriv K0C) (K0C_d 2 z) z :=
  (hasDerivAt_K0C_d 1 hz).congr_of_eventuallyEq
    (eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz) fun _ hw => deriv_K0C_eq_on hw)

private lemma deriv_deriv_K0C_eq_on {z : ℂ} (hz : 0 < z.re) : deriv (deriv K0C) z = K0C_d 2 z :=
  (hasDerivAt_deriv_K0C hz).deriv

private lemma K0C_ode {z : ℂ} (hz : 0 < z.re) :
    z * deriv (deriv K0C) z + deriv K0C z - z * K0C z = 0 := by
  rw [deriv_deriv_K0C_eq_on hz, deriv_K0C_eq_on hz, ← K0C_d_zero]
  unfold K0C_d
  have h0 := integrableOn_K0C_d_integrand 0 hz
  have h1 := integrableOn_K0C_d_integrand 1 hz
  have h2 := integrableOn_K0C_d_integrand 2 hz
  have h21 : IntegrableOn (fun u : ℝ =>
      z * ((-1 : ℂ) ^ 2 * (Real.cosh u : ℂ) ^ 2 * Complex.exp (-z * (Real.cosh u : ℂ))) +
      (-1 : ℂ) ^ 1 * (Real.cosh u : ℂ) ^ 1 * Complex.exp (-z * (Real.cosh u : ℂ))) (Ioi 0) :=
    (h2.const_mul z).add h1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h2.const_mul z) h1,
    ← integral_sub h21 (h0.const_mul z)]
  let G : ℝ → ℂ := fun u => -(Real.sinh u : ℂ) * Complex.exp (-z * (Real.cosh u : ℂ))
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt G
      ((z * ((-1 : ℂ) ^ 2 * (Real.cosh u : ℂ) ^ 2 * Complex.exp (-z * (Real.cosh u : ℂ))) +
        (-1 : ℂ) ^ 1 * (Real.cosh u : ℂ) ^ 1 * Complex.exp (-z * (Real.cosh u : ℂ))) -
        z * ((-1 : ℂ) ^ 0 * (Real.cosh u : ℂ) ^ 0 * Complex.exp (-z * (Real.cosh u : ℂ)))) u := fun u _ => by
    have he : HasDerivAt (fun x : ℝ => Complex.exp (-z * (Real.cosh x : ℂ)))
        ((-z * (Real.sinh u : ℂ)) * Complex.exp (-z * (Real.cosh u : ℂ))) u :=
      ((Complex.hasDerivAt_exp _).comp u ((Real.hasDerivAt_cosh u).ofReal_comp.const_mul (-z))).congr_deriv (by ring)
    refine ((Real.hasDerivAt_sinh u).ofReal_comp.neg.mul he).congr_deriv ?_
    simp only [Pi.neg_apply]
    have hcs : (Real.cosh u : ℂ) ^ 2 - (Real.sinh u : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cosh_sq_sub_sinh_sq u
    linear_combination -z * Complex.exp (-z * (Real.cosh u : ℂ)) * hcs
  have htend : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun u : ℝ => Real.cosh u * Real.exp (-z.re * Real.cosh u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => z.re⁻¹ * ((z.re * Real.cosh u) ^ 1 * Real.exp (-(z.re * Real.cosh u))))
          atTop (𝓝 0) := by
        simpa using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_cosh_atTop.const_mul_atTop hz)).const_mul z.re⁻¹
      have hz' : z.re ≠ 0 := hz.ne'
      exact h1.congr fun u => by simp only [pow_one, neg_mul]; field_simp
    refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) hdom
    simp only [G, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, (Real.sinh_lt_cosh u).le⟩) (Real.exp_pos _).le
    rw [Real.cosh_eq, Real.sinh_eq]; linarith [Real.exp_pos u, Real.exp_pos (-u)]
  simpa [G] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (h21.sub (h0.const_mul z)) htend

private lemma norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => Complex.exp ((x : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) (Icc 0 1) t :=
    fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t := by
        simpa using (hasDerivAt_id' t).ofReal_comp.mul_const w
      exact (((Complex.hasDerivAt_exp _).comp t h1).congr_deriv (by ring)).hasDerivWithinAt
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ ‖w‖ := fun t ht => by
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * w).re ≤ 0 := by simp [Complex.mul_re]; exact mul_nonpos_of_nonneg_of_nonpos ht.1 hw
    calc ‖w‖ * Real.exp ((t : ℂ) * w).re ≤ ‖w‖ * Real.exp 0 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg w)
      _ = ‖w‖ := by simp
  simpa using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

private lemma K0C_sub_neg_log_le {z : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hre : z.re = ε) :
    ‖K0C z - ((-Real.log ε : ℝ) : ℂ)‖ ≤ ‖z‖ / ε + 2 := by
  have hz : 0 < z.re := by linarith
  have hL : 0 < -Real.log ε := by linarith [Real.log_neg hε0 hε1]
  have hint : IntegrableOn (fun u : ℝ => Complex.exp (-z * (Real.cosh u : ℂ))) (Ioi 0) := by
    simpa [K0C_d] using integrableOn_K0C_d_integrand 0 hz
  have hsplit : K0C z = (∫ u in Ioc (0 : ℝ) (-Real.log ε), Complex.exp (-z * (Real.cosh u : ℂ))) +
      (∫ u in Ioi (-Real.log ε), Complex.exp (-z * (Real.cosh u : ℂ))) := by
    unfold K0C
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hL.le)), Ioc_union_Ioi_eq_Ioi hL.le]
  have hp1 : ‖(∫ u in Ioc (0 : ℝ) (-Real.log ε), Complex.exp (-z * (Real.cosh u : ℂ))) -
      ((-Real.log ε : ℝ) : ℂ)‖ ≤ ‖z‖ / ε := by
    rw [show ((-Real.log ε : ℝ) : ℂ) = ∫ _ in Ioc (0 : ℝ) (-Real.log ε), (1 : ℂ) by simp [max_eq_left hL.le],
      ← integral_sub (hint.mono_set Ioc_subset_Ioi_self) (integrableOn_const (by simp))]
    calc _ ≤ ∫ u in Ioc (0 : ℝ) (-Real.log ε), ‖Complex.exp (-z * (Real.cosh u : ℂ)) - 1‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioc (0 : ℝ) (-Real.log ε), ‖z‖ * Real.exp u :=
          setIntegral_mono_on ((hint.mono_set Ioc_subset_Ioi_self).sub (integrableOn_const (by simp))).norm
            ((continuous_const.mul Real.continuous_exp).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            measurableSet_Ioc fun u hu => by
              have h1 := norm_exp_sub_one_le_of_re_nonpos (w := -z * (Real.cosh u : ℂ))
                (by simp [Complex.mul_re]; nlinarith [Real.cosh_pos u])
              rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos u).le] at h1
              refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
              rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith [hu.1] : -u ≤ u)]
      _ = ‖z‖ * (ε⁻¹ - 1) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hL.le, integral_exp,
            Real.exp_neg, Real.exp_log hε0, Real.exp_zero]
      _ ≤ ‖z‖ / ε := by rw [div_eq_mul_inv]; nlinarith [norm_nonneg z]
  have hp2 : ‖∫ u in Ioi (-Real.log ε), Complex.exp (-z * (Real.cosh u : ℂ))‖ ≤ 2 := by
    obtain ⟨hFi, hval⟩ := integral_exp_neg_mul_exp (-Real.log ε) (by linarith : 0 < ε / 2)
    calc _ ≤ ∫ u in Ioi (-Real.log ε), ‖Complex.exp (-z * (Real.cosh u : ℂ))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (-Real.log ε), 2 * ((ε / 2) * Real.exp u * Real.exp (-(ε / 2) * Real.exp u)) :=
          setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hL.le)).norm (hFi.const_mul 2) measurableSet_Ioi
            fun u hu => by
              rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
                Complex.ofReal_im, mul_zero, sub_zero, hre]
              have heu : 1 ≤ ε * Real.exp u := by
                have h1 : ε⁻¹ ≤ Real.exp u := by rw [← Real.exp_log hε0, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (le_of_lt hu)
                simpa [mul_inv_cancel₀ hε0.ne'] using mul_le_mul_of_nonneg_left h1 hε0.le
              have hcosh : Real.exp u / 2 ≤ Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
              have hexp : Real.exp (-ε * Real.cosh u) ≤ Real.exp (-(ε / 2) * Real.exp u) :=
                Real.exp_le_exp.mpr (by nlinarith)
              nlinarith [Real.exp_pos (-(ε / 2) * Real.exp u)]
      _ = 2 * Real.exp (-(1 / 2 : ℝ)) := by
          rw [integral_const_mul, hval, Real.exp_neg, Real.exp_log hε0]; congr 2; field_simp
      _ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
  calc ‖K0C z - ((-Real.log ε : ℝ) : ℂ)‖
      = ‖((∫ u in Ioc (0 : ℝ) (-Real.log ε), Complex.exp (-z * (Real.cosh u : ℂ))) - ((-Real.log ε : ℝ) : ℂ)) +
          (∫ u in Ioi (-Real.log ε), Complex.exp (-z * (Real.cosh u : ℂ)))‖ := by rw [hsplit]; congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hp1 hp2)

private lemma besselK0_le_exp_of_ge_one {t : ℝ} (ht : 1 ≤ t) : besselK0 t ≤ 4 * Real.exp (-t) := by
  have ht0 : 0 < t := by linarith
  have h := K0C_norm_le (z := (t : ℂ)) (by simpa using ht0)
  rw [K0C_ofReal ht0, Complex.norm_real, Real.norm_of_nonneg (besselK0_nonneg t)] at h
  simp only [Complex.ofReal_re] at h
  have hlog : Real.log (1 + 2 / t) ≤ 2 / t := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / t)]
  have h2t : 2 / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
  have h1t : 1 / t ≤ 1 := by rw [div_le_one ht0]; linarith
  rw [show Real.exp (-t) / t = Real.exp (-t) * (1 / t) by ring] at h
  nlinarith [Real.exp_pos (-t)]

private lemma deriv_K0C_norm_le_exp {z : ℂ} (hz : 2 ≤ z.re) :
    ‖deriv K0C z‖ ≤ 8 * Real.exp (-z.re / 2) := by
  have hz0 : 0 < z.re := by linarith
  rw [deriv_K0C_eq_on hz0]; unfold K0C_d
  calc _ ≤ ∫ u in Ioi (0 : ℝ), ‖(-1 : ℂ) ^ 1 * (Real.cosh u : ℂ) ^ 1 * Complex.exp (-z * (Real.cosh u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), 2 * Real.exp (-(z.re / 2) * Real.cosh u) :=
        setIntegral_mono_on (integrableOn_K0C_d_integrand 1 hz0).norm
          ((integrableOn_exp_neg_mul_cosh (by linarith : 0 < z.re / 2)).const_mul 2) measurableSet_Ioi fun u _ => by
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, pow_one,
              Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos u).le, Complex.norm_exp]
            simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            have hc : Real.cosh u ≤ Real.exp ((z.re / 2) * Real.cosh u) :=
              (by nlinarith [Real.cosh_pos u] : Real.cosh u ≤ (z.re / 2) * Real.cosh u).trans
                (by linarith [Real.add_one_le_exp ((z.re / 2) * Real.cosh u)])
            have h1 : Real.exp ((z.re / 2) * Real.cosh u) * Real.exp (-z.re * Real.cosh u) =
                Real.exp (-(z.re / 2) * Real.cosh u) := by rw [← Real.exp_add]; congr 1; ring
            calc Real.cosh u * Real.exp (-z.re * Real.cosh u)
                ≤ Real.exp ((z.re / 2) * Real.cosh u) * Real.exp (-z.re * Real.cosh u) :=
                  mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
              _ = Real.exp (-(z.re / 2) * Real.cosh u) := h1
              _ ≤ 2 * Real.exp (-(z.re / 2) * Real.cosh u) := by linarith [Real.exp_pos (-(z.re / 2) * Real.cosh u)]
    _ = 2 * besselK0 (z.re / 2) := by rw [integral_const_mul]; rfl
    _ ≤ 8 * Real.exp (-z.re / 2) := by
        have h := besselK0_le_exp_of_ge_one (by linarith : 1 ≤ z.re / 2)
        rw [show -(z.re / 2) = -z.re / 2 by ring] at h; linarith

private lemma besselK0_le_max_log {t : ℝ} (ht : 0 < t) : besselK0 t ≤ max (-Real.log t) 0 + 3 := by
  by_cases ht1 : t < 1
  · have h := K0C_sub_neg_log_le (z := (t : ℂ)) ht ht1 rfl
    rw [K0C_ofReal ht, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg ht.le, div_self ht.ne'] at h
    linarith [(abs_le.mp h).2, le_max_left (-Real.log t) 0]
  · push Not at ht1
    have he : Real.exp (-t) ≤ 0.5 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 0.5 := by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith [besselK0_le_exp_of_ge_one ht1, le_max_right (-Real.log t) 0]

private lemma tendsto_mul_K0C_zero : Tendsto (fun t : ℝ => (t : ℂ) * K0C (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun t : ℝ => -t * Real.log t + 3 * t) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(Real.log t * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).neg
    have h2 : Tendsto (fun t : ℝ => 3 * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (f := id) (a := (0 : ℝ)) tendsto_id).const_mul (3 : ℝ)
    exact (by simpa using h1.add h2 : Tendsto (fun t : ℝ => -(Real.log t * t) + 3 * t) (𝓝[>] 0) (𝓝 0)).congr
      fun _ => by ring
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, K0C_ofReal ht.1,
    Complex.norm_real, Real.norm_of_nonneg (besselK0_nonneg t)]
  have hle := besselK0_le_max_log ht.1
  rw [max_eq_left (by linarith [Real.log_neg ht.1 ht.2])] at hle
  linarith [mul_le_mul_of_nonneg_left hle ht.1.le]

private lemma tendsto_neg_mul_deriv_K0C_zero :
    Tendsto (fun t : ℝ => -(t : ℂ) * deriv K0C (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  have heq : ∀ t > (0 : ℝ), -(t : ℂ) * deriv K0C (t : ℂ) =
      ((Real.exp (-t) + ∫ u in Ioi (0 : ℝ), t * Real.exp (-u) * Real.exp (-t * Real.cosh u) : ℝ) : ℂ) := by
    intro t ht
    rw [deriv_K0C_eq_on (by simpa using ht)]
    unfold K0C_d
    have hint_r : IntegrableOn (fun u => t * Real.cosh u * Real.exp (-t * Real.cosh u)) (Ioi 0) :=
      ((integrableOn_cosh_pow_mul_exp ht 1).const_mul t).congr (ae_of_all _ fun _ => by simp [pow_one, mul_assoc])
    have hof := Complex.ofRealCLM.integral_comp_comm hint_r
    simp only [Complex.ofRealCLM_apply] at hof
    rw [← integral_const_mul, show (∫ u in Ioi (0 : ℝ), -(t : ℂ) *
      ((-1 : ℂ) ^ 1 * (Real.cosh u : ℂ) ^ 1 * Complex.exp (-(t : ℂ) * (Real.cosh u : ℂ)))) =
      ((∫ u in Ioi (0 : ℝ), t * Real.cosh u * Real.exp (-t * Real.cosh u) : ℝ) : ℂ) from by
        rw [← hof]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
          simp only [pow_one, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]; ring]
    congr 1
    obtain ⟨hsi, hsinh⟩ := integral_sinh_mul_exp_neg_mul_cosh le_rfl ht
    simp only [Real.cosh_zero, mul_one] at hsinh
    have hexp_int : IntegrableOn (fun u => t * Real.exp (-u) * Real.exp (-t * Real.cosh u)) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul t).mono' (by fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => by
          rw [Real.norm_of_nonneg (by positivity), neg_one_mul]
          exact mul_le_of_le_one_right (mul_nonneg ht.le (Real.exp_pos _).le)
            (Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos u])))
    rw [← hsinh, ← integral_add hsi hexp_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      rw [show Real.cosh u = Real.sinh u + Real.exp (-u) by rw [Real.cosh_eq, Real.sinh_eq]; ring]; ring
  have hreal : Tendsto (fun t : ℝ => Real.exp (-t) +
      ∫ u in Ioi (0 : ℝ), t * Real.exp (-u) * Real.exp (-t * Real.cosh u)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ => Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => ∫ u in Ioi (0 : ℝ), t * Real.exp (-u) * Real.exp (-t * Real.cosh u))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero'
        (eventually_of_mem self_mem_nhdsWithin fun t ht => setIntegral_nonneg measurableSet_Ioi fun _ _ =>
          mul_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le) (Real.exp_pos _).le)
        (eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      have ht0 : 0 < t := ht
      calc _ ≤ ∫ u in Ioi (0 : ℝ), t * Real.exp (-1 * u) :=
            setIntegral_mono_on
              (((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul t).mono' (by fun_prop)
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => by
                  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht0.le (Real.exp_pos _).le) (Real.exp_pos _).le),
                    neg_one_mul]
                  exact mul_le_of_le_one_right (mul_nonneg ht0.le (Real.exp_pos _).le)
                    (Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos u]))))
              ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul t) measurableSet_Ioi fun u _ => by
                rw [neg_one_mul]
                exact mul_le_of_le_one_right (mul_nonneg ht0.le (Real.exp_pos _).le)
                  (Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos u]))
        _ = t := by rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0]; norm_num
    simpa using h1.add h2
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr'
    (eventually_of_mem self_mem_nhdsWithin fun t ht => (heq t ht).symm)

private lemma wronskian_eq {z : ℂ} (hz : 0 < z.re) :
    deriv I0C z * K0C z - I0C z * deriv K0C z = 1 / z := by
  let H : ℂ → ℂ := fun w => w * (deriv I0C w * K0C w - I0C w * deriv K0C w)
  have hH_deriv : ∀ w ∈ {w : ℂ | 0 < w.re}, HasDerivAt H 0 w := fun w hw => by
    have hI0 : HasDerivAt I0C (deriv I0C w) w := (hasDerivAt_I0C w).congr_deriv (congrFun deriv_I0C_eq.symm w)
    have hI1 : HasDerivAt (deriv I0C) (deriv (deriv I0C) w) w := by
      rw [deriv_deriv_I0C_eq, deriv_I0C_eq]; exact hasDerivAt_I0C_d1 w
    have hK0 := (hasDerivAt_K0C hw).congr_deriv (deriv_K0C_eq_on hw).symm
    have hK1 := (hasDerivAt_deriv_K0C hw).congr_deriv (deriv_deriv_K0C_eq_on hw).symm
    refine ((hasDerivAt_id' w).mul ((hI1.mul hK0).sub (hI0.mul hK1))).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination K0C w * I0C_ode w - I0C w * K0C_ode hw
  have hconv : Convex ℝ {w : ℂ | 0 < w.re} := fun x hx y hy a b ha hb hab => by
    simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | _
    · rw [zero_add] at hab; subst hab; simpa using hy
    · nlinarith
  have hH_const : ∀ t > (0 : ℝ), H (t : ℂ) = H z := fun t ht =>
    is_const_of_hasDerivAt_zero_of_convex (isOpen_lt continuous_const Complex.continuous_re)
      hconv hH_deriv (by simpa using ht) hz
  have hH_lim : Tendsto (fun t : ℝ => H (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have hI0 : Tendsto (fun t : ℝ => I0C (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ => I0C (t : ℂ)) := differentiable_I0C.continuous.comp Complex.continuous_ofReal
      simpa [I0C_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hI1 : Tendsto (fun t : ℝ => deriv I0C (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : deriv I0C 0 = 0 := by rw [deriv_I0C_eq]; unfold I0C_d1; simp [zero_pow (Nat.succ_ne_zero _)]
      have hc1' : Continuous (deriv I0C) := by
        rw [deriv_I0C_eq]; exact continuous_iff_continuousAt.mpr fun w => (hasDerivAt_I0C_d1 w).continuousAt
      have hc1 : Continuous (fun t : ℝ => deriv I0C (t : ℂ)) := hc1'.comp Complex.continuous_ofReal
      simpa [h0] using (hc1.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsum : Tendsto (fun t : ℝ => deriv I0C (t : ℂ) * ((t : ℂ) * K0C (t : ℂ)) +
        I0C (t : ℂ) * (-(t : ℂ) * deriv K0C (t : ℂ))) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hI1.mul tendsto_mul_K0C_zero).add (hI0.mul tendsto_neg_mul_deriv_K0C_zero)
    exact hsum.congr fun _ => by simp only [H]; ring
  have hHz : H z = 1 := tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ))
    (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht => (hH_const t ht).symm)) hH_lim
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [eq_div_iff hz0, mul_comm]; exact hHz

-- ### Section 5: `St` holomorphicity, 3rd-order ODE, and 3-parameter representation

private noncomputable def hk : ℕ → ℝ → ℂ → ℂ
  | 0, t, z => 2 * z / ((t : ℂ) ^ 2 - z ^ 2)
  | 1, t, z => 2 * ((t : ℂ) ^ 2 + z ^ 2) / ((t : ℂ) ^ 2 - z ^ 2) ^ 2
  | 2, t, z => 4 * z * (3 * (t : ℂ) ^ 2 + z ^ 2) / ((t : ℂ) ^ 2 - z ^ 2) ^ 3
  | _, t, z => 12 * ((t : ℂ) ^ 4 + 6 * (t : ℂ) ^ 2 * z ^ 2 + z ^ 4) / ((t : ℂ) ^ 2 - z ^ 2) ^ 4

private noncomputable def J_st (k : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ((besselK0 t ^ 2 : ℝ) : ℂ) * hk k t z

private lemma sq_sub_sq_norm_ge {z : ℂ} (hz : 0 < z.im) :
    ∃ c > (0 : ℝ), ∀ w ∈ Metric.ball z (z.im / 2), ∀ t : ℝ, c * (t ^ 2 + 1) ≤ ‖(t : ℂ) ^ 2 - w ^ 2‖ := by
  let y : ℝ := z.im / 2
  let R : ℝ := ‖z‖ + y
  let M : ℝ := max (2 * R) 1
  let c : ℝ := min (y ^ 2 / (M ^ 2 + 1)) (1 / 4)
  have hy : 0 < y := by positivity
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM2R : 2 * R ≤ M := le_max_left _ _
  refine ⟨c, lt_min (by positivity) (by norm_num), fun w hw t => ?_⟩
  have hdist : ‖w - z‖ < y := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hw_im : y < w.im := by
    have h1 : |w.im - z.im| ≤ ‖w - z‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    have hlt := (abs_lt.mp (lt_of_le_of_lt h1 hdist)).1
    dsimp only [y] at hlt ⊢; linarith
  have hw_norm : ‖w‖ ≤ R := by
    have h1 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
    dsimp only [R]; linarith
  by_cases htM : |t| ≤ M
  · have ht2 : t ^ 2 + 1 ≤ M ^ 2 + 1 := by
      have : t ^ 2 ≤ M ^ 2 := (sq_abs t).symm ▸ pow_le_pow_left₀ (abs_nonneg t) htM 2
      linarith
    have hsub : y ≤ ‖(t : ℂ) - w‖ := by
      have h1 := Complex.abs_im_le_norm ((t : ℂ) - w)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos (lt_trans hy hw_im)] at h1; linarith
    have hadd : y ≤ ‖(t : ℂ) + w‖ := by
      have h1 := Complex.abs_im_le_norm ((t : ℂ) + w)
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, abs_of_pos (lt_trans hy hw_im)] at h1; linarith
    rw [show (t : ℂ) ^ 2 - w ^ 2 = ((t : ℂ) - w) * ((t : ℂ) + w) by ring, norm_mul]
    calc c * (t ^ 2 + 1) ≤ (y ^ 2 / (M ^ 2 + 1)) * (M ^ 2 + 1) :=
          mul_le_mul (min_le_left _ _) ht2 (by positivity) (by positivity)
      _ = y * y := by rw [div_mul_cancel₀ _ (by positivity), sq]
      _ ≤ ‖(t : ℂ) - w‖ * ‖(t : ℂ) + w‖ := mul_le_mul hsub hadd hy.le (norm_nonneg _)
  · push Not at htM
    have ht1 : 1 ≤ t ^ 2 := by have : 1 < |t| := lt_of_le_of_lt hM1 htM; nlinarith [sq_abs t]
    have htR : 4 * R ^ 2 ≤ t ^ 2 := by have : 2 * R < |t| := lt_of_le_of_lt hM2R htM; nlinarith [sq_abs t, show 0 ≤ R by positivity]
    have hrev := norm_sub_norm_le ((t : ℂ) ^ 2) (w ^ 2)
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hrev
    have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
    have h14 : c ≤ 1 / 4 := min_le_right _ _
    nlinarith

private lemma sq_sub_sq_ne_zero {z : ℂ} (hz : 0 < z.im) (t : ℝ) : (t : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  obtain ⟨c, hc, hge⟩ := sq_sub_sq_norm_ge hz
  exact norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hge z (Metric.mem_ball_self (by linarith)) t)).ne'

private lemma hk_bound {z : ℂ} (hz : 0 < z.im) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ w ∈ Metric.ball z (z.im / 2), ∀ t : ℝ, ‖hk k t w‖ ≤ C := by
  obtain ⟨c, hc, hge⟩ := sq_sub_sq_norm_ge hz
  let R : ℝ := ‖z‖ + z.im / 2
  have hwn : ∀ w ∈ Metric.ball z (z.im / 2), ‖w‖ ≤ R := fun w hw => by
    have h1 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
    have h2 : ‖w - z‖ < z.im / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    dsimp only [R]; linarith
  have hbase : ∀ w ∈ Metric.ball z (z.im / 2), ∀ t : ℝ, ∀ m : ℕ,
      c ^ m * (t ^ 2 + 1) ^ m ≤ ‖(t : ℂ) ^ 2 - w ^ 2‖ ^ m := fun w hw t m =>
    (mul_pow c (t ^ 2 + 1) m).symm ▸ pow_le_pow_left₀ (by positivity) (hge w hw t) m
  have h1le : ∀ t : ℝ, 1 ≤ t ^ 2 + 1 := fun t => by nlinarith
  match k with
  | 0 =>
    refine ⟨(2 * R + 1) / c, by positivity, fun w hw t => ?_⟩
    have hwR := hwn w hw; simp only [hk, norm_div, norm_mul, Complex.norm_ofNat]
    calc _ ≤ (2 * R + 1) / (c * (t ^ 2 + 1)) := div_le_div₀ (by positivity) (by linarith) (by positivity) (hge w hw t)
      _ ≤ (2 * R + 1) / c := div_le_div_of_nonneg_left (by positivity) hc (by nlinarith [h1le t])
  | 1 =>
    refine ⟨2 * (1 + R ^ 2) / c ^ 2, by positivity, fun w hw t => ?_⟩
    have hwR := hwn w hw; simp only [hk, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    have h1 : ‖(t : ℂ) ^ 2 + w ^ 2‖ ≤ t ^ 2 + R ^ 2 := (norm_add_le _ _).trans (by simp [sq_abs]; nlinarith [norm_nonneg w])
    have hnum : 2 * ‖(t : ℂ) ^ 2 + w ^ 2‖ ≤ 2 * (1 + R ^ 2) * (t ^ 2 + 1) ^ 2 := by
      have h2 : t ^ 2 + R ^ 2 ≤ (1 + R ^ 2) * (t ^ 2 + 1) := by nlinarith
      have h3 : t ^ 2 + 1 ≤ (t ^ 2 + 1) ^ 2 := by nlinarith [h1le t]
      nlinarith [show 0 ≤ 1 + R ^ 2 by positivity]
    calc _ ≤ (2 * (1 + R ^ 2) * (t ^ 2 + 1) ^ 2) / (c ^ 2 * (t ^ 2 + 1) ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) (hbase w hw t 2)
      _ = _ := by have : (t ^ 2 + 1) ^ 2 ≠ 0 := (by positivity); field_simp
  | 2 =>
    refine ⟨4 * (R + 1) * (3 + R ^ 2) / c ^ 3, by positivity, fun w hw t => ?_⟩
    have hwR := hwn w hw; simp only [hk, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    have h1 : ‖3 * (t : ℂ) ^ 2 + w ^ 2‖ ≤ 3 * t ^ 2 + R ^ 2 :=
      (norm_add_le _ _).trans (by simp [sq_abs]; nlinarith [norm_nonneg w])
    have hnum : ‖3 * (t : ℂ) ^ 2 + w ^ 2‖ ≤ (3 + R ^ 2) * (t ^ 2 + 1) ^ 3 := by
      have h2 : 3 * t ^ 2 + R ^ 2 ≤ (3 + R ^ 2) * (t ^ 2 + 1) := by nlinarith
      have h3 : t ^ 2 + 1 ≤ (t ^ 2 + 1) ^ 3 := by nlinarith [h1le t, sq_nonneg (t ^ 2 + 1)]
      nlinarith [show 0 ≤ 3 + R ^ 2 by positivity]
    calc _ ≤ (4 * (R + 1) * ((3 + R ^ 2) * (t ^ 2 + 1) ^ 3)) / (c ^ 3 * (t ^ 2 + 1) ^ 3) :=
          div_le_div₀ (by positivity)
            (mul_le_mul (by linarith : 4 * ‖w‖ ≤ 4 * (R + 1)) hnum (norm_nonneg _) (by positivity))
            (by positivity) (hbase w hw t 3)
      _ = _ := by have : (t ^ 2 + 1) ^ 3 ≠ 0 := (by positivity); field_simp
  | _ + 3 =>
    refine ⟨12 * (1 + 6 * R ^ 2 + R ^ 4) / c ^ 4, by positivity, fun w hw t => ?_⟩
    have hwR := hwn w hw; simp only [hk, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    have h1 : ‖(t : ℂ) ^ 4 + 6 * (t : ℂ) ^ 2 * w ^ 2 + w ^ 4‖ ≤ t ^ 4 + 6 * t ^ 2 * R ^ 2 + R ^ 4 := by
      have ht4 : |t| ^ 4 = t ^ 4 := by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
      have htri : ‖(t : ℂ) ^ 4 + 6 * (t : ℂ) ^ 2 * w ^ 2 + w ^ 4‖ ≤
          t ^ 4 + 6 * t ^ 2 * ‖w‖ ^ 2 + ‖w‖ ^ 4 := by
        calc _ ≤ ‖(t : ℂ) ^ 4 + 6 * (t : ℂ) ^ 2 * w ^ 2‖ + ‖w ^ 4‖ := norm_add_le _ _
          _ ≤ ‖(t : ℂ) ^ 4‖ + ‖6 * (t : ℂ) ^ 2 * w ^ 2‖ + ‖w ^ 4‖ := by linarith [norm_add_le ((t : ℂ) ^ 4) (6 * (t : ℂ) ^ 2 * w ^ 2)]
          _ = _ := by simp [norm_pow, sq_abs, ht4]
      have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hwR 2
      have hw4 : ‖w‖ ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (norm_nonneg w) hwR 4
      nlinarith [sq_nonneg t]
    have h2 : t ^ 4 + 6 * t ^ 2 * R ^ 2 + R ^ 4 ≤ (1 + 6 * R ^ 2 + R ^ 4) * (t ^ 2 + 1) ^ 2 := by
      have : 0 ≤ 2 * t ^ 2 + 1 + 6 * R ^ 2 * t ^ 4 + 6 * R ^ 2 * t ^ 2 + 6 * R ^ 2 +
          R ^ 4 * t ^ 4 + 2 * R ^ 4 * t ^ 2 := by positivity
      linarith
    have h3 : (t ^ 2 + 1) ^ 2 ≤ (t ^ 2 + 1) ^ 4 := by
      have h12 : 1 ≤ (t ^ 2 + 1) ^ 2 := by nlinarith [h1le t]
      have hq : (t ^ 2 + 1) ^ 4 = ((t ^ 2 + 1) ^ 2) ^ 2 := by ring
      nlinarith [hq]
    have hnum : 12 * ‖(t : ℂ) ^ 4 + 6 * (t : ℂ) ^ 2 * w ^ 2 + w ^ 4‖ ≤
        12 * (1 + 6 * R ^ 2 + R ^ 4) * (t ^ 2 + 1) ^ 4 := by nlinarith [show 0 ≤ 1 + 6 * R ^ 2 + R ^ 4 by positivity]
    calc _ ≤ (12 * (1 + 6 * R ^ 2 + R ^ 4) * (t ^ 2 + 1) ^ 4) / (c ^ 4 * (t ^ 2 + 1) ^ 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) (hbase w hw t 4)
      _ = _ := by have : (t ^ 2 + 1) ^ 4 ≠ 0 := (by positivity); field_simp

private lemma hasDerivAt_hk {t : ℝ} {z : ℂ} (hz : 0 < z.im) (k : ℕ) (hk_lt : k < 3) :
    HasDerivAt (fun w => hk k t w) (hk (k + 1) t z) z := by
  have hd := sq_sub_sq_ne_zero hz t
  have hden : HasDerivAt (fun w : ℂ => (t : ℂ) ^ 2 - w ^ 2) (-2 * z) z :=
    ((hasDerivAt_const z ((t : ℂ) ^ 2)).sub (hasDerivAt_pow 2 z)).congr_deriv (by simp)
  match k with
  | 0 =>
    exact (((hasDerivAt_id' z).const_mul (2 : ℂ)).div hden hd).congr_deriv (by simp only [hk]; field_simp; ring)
  | 1 =>
    have hnum : HasDerivAt (fun w : ℂ => 2 * ((t : ℂ) ^ 2 + w ^ 2)) (4 * z) z :=
      (((hasDerivAt_const z ((t : ℂ) ^ 2)).add (hasDerivAt_pow 2 z)).const_mul (2 : ℂ)).congr_deriv (by simp; ring)
    have hden2 : HasDerivAt (fun w : ℂ => ((t : ℂ) ^ 2 - w ^ 2) ^ 2) (2 * ((t : ℂ) ^ 2 - z ^ 2) * (-2 * z)) z :=
      ((hden.mul hden).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply, sq])).congr_deriv (by ring)
    exact (hnum.div hden2 (pow_ne_zero 2 hd)).congr_deriv (by simp only [hk]; field_simp; ring)
  | 2 =>
    have hnum1 : HasDerivAt (fun w : ℂ => 3 * (t : ℂ) ^ 2 + w ^ 2) (2 * z) z :=
      ((hasDerivAt_const z (3 * (t : ℂ) ^ 2)).add (hasDerivAt_pow 2 z)).congr_deriv (by simp)
    have hnum : HasDerivAt (fun w : ℂ => 4 * w * (3 * (t : ℂ) ^ 2 + w ^ 2))
        (4 * (3 * (t : ℂ) ^ 2 + z ^ 2) + 4 * z * (2 * z)) z :=
      (((hasDerivAt_id' z).const_mul (4 : ℂ)).mul hnum1).congr_deriv (by ring)
    have hden3 : HasDerivAt (fun w : ℂ => ((t : ℂ) ^ 2 - w ^ 2) ^ 3) (3 * ((t : ℂ) ^ 2 - z ^ 2) ^ 2 * (-2 * z)) z :=
      (((hden.mul hden).mul hden).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply]; ring)).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
    exact (hnum.div hden3 (pow_ne_zero 3 hd)).congr_deriv (by simp only [hk]; field_simp; ring)
  | _ + 3 => omega

private lemma integrableOn_J_st_integrand (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun t : ℝ => ((besselK0 t ^ 2 : ℝ) : ℂ) * hk k t z) (Ioi 0) := by
  obtain ⟨C, _, hbdd⟩ := hk_bound hz k
  have hhk_c : Continuous (fun t : ℝ => hk k t z) := by
    rcases k with _ | _ | _ | k
    · exact continuous_const.div (by fun_prop) (sq_sub_sq_ne_zero hz)
    · exact (by fun_prop : Continuous fun t : ℝ => 2 * ((t : ℂ) ^ 2 + z ^ 2)).div
        (by fun_prop) (fun t => pow_ne_zero 2 (sq_sub_sq_ne_zero hz t))
    · exact (by fun_prop : Continuous fun t : ℝ => 4 * z * (3 * (t : ℂ) ^ 2 + z ^ 2)).div
        (by fun_prop) (fun t => pow_ne_zero 3 (sq_sub_sq_ne_zero hz t))
    · exact (by fun_prop : Continuous fun t : ℝ =>
        12 * ((t : ℂ) ^ 4 + 6 * (t : ℂ) ^ 2 * z ^ 2 + z ^ 4)).div
        (by fun_prop) (fun t => pow_ne_zero 4 (sq_sub_sq_ne_zero hz t))
  refine (integrableOn_besselK0_sq.const_mul C).mono'
    ((Complex.continuous_ofReal.comp_stronglyMeasurable (stronglyMeasurable_besselK0.pow 2)).mul
      hhk_c.stronglyMeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hbdd z (Metric.mem_ball_self (by linarith)) t) (sq_nonneg _)

private lemma hasDerivAt_J_st (k : ℕ) (hk_lt : k < 3) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (J_st k) (J_st (k + 1) z) z := by
  obtain ⟨C, _, hbdd⟩ := hk_bound hz (k + 1)
  have hbim : ∀ w ∈ Metric.ball z (z.im / 2), 0 < w.im := fun w hw => by
    have hdist : ‖w - z‖ < z.im / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h1 : |w.im - z.im| ≤ ‖w - z‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 hdist)).1]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w t => ((besselK0 t ^ 2 : ℝ) : ℂ) * hk k t w)
    (F' := fun w t => ((besselK0 t ^ 2 : ℝ) : ℂ) * hk (k + 1) t w)
    (bound := fun t => C * besselK0 t ^ 2)
    (Metric.ball_mem_nhds z (by linarith : 0 < z.im / 2))
    (eventually_of_mem (Metric.ball_mem_nhds z (by linarith : 0 < z.im / 2)) fun w hw =>
      (integrableOn_J_st_integrand k (hbim w hw)).aestronglyMeasurable)
    (integrableOn_J_st_integrand k hz) (integrableOn_J_st_integrand (k + 1) hz).aestronglyMeasurable
    (ae_of_all _ fun t w hw => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hbdd w hw t) (sq_nonneg _))
    (integrableOn_besselK0_sq.const_mul C)
    (ae_of_all _ fun t w hw => (hasDerivAt_hk (hbim w hw) k hk_lt).const_mul _)).2

private lemma St_eq_J_st (z : ℂ) : St z = (1 / ((π : ℂ) * I)) * J_st 0 z := by
  unfold St J_st hk; rw [← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp only [div_eq_mul_inv, mul_inv]; ring

theorem differentiableOn_St : DifferentiableOn ℂ St {z : ℂ | 0 < z.im} := fun _ hz =>
  (((hasDerivAt_J_st 0 (by omega) hz).const_mul (1 / ((π : ℂ) * I))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall St_eq_J_st)).differentiableAt.differentiableWithinAt

private noncomputable def M_op (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 3 * deriv (deriv (deriv y)) z + 3 * z ^ 2 * deriv (deriv y) z +
    z * deriv y z - 4 * z ^ 3 * deriv y z - 4 * z ^ 2 * y z

private lemma St_derivs {z : ℂ} (hz : 0 < z.im) :
    deriv St z = (1 / ((π : ℂ) * I)) * J_st 1 z ∧
    deriv (deriv St) z = (1 / ((π : ℂ) * I)) * J_st 2 z ∧
    deriv (deriv (deriv St)) z = (1 / ((π : ℂ) * I)) * J_st 3 z := by
  have hop : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd1 : ∀ w, 0 < w.im → deriv St w = (1 / ((π : ℂ) * I)) * J_st 1 w := fun w hw =>
    (((hasDerivAt_J_st 0 (by omega) hw).const_mul _).congr_of_eventuallyEq (Filter.Eventually.of_forall St_eq_J_st)).deriv
  have hd2 : ∀ w, 0 < w.im → deriv (deriv St) w = (1 / ((π : ℂ) * I)) * J_st 2 w := fun w hw =>
    (((hasDerivAt_J_st 1 (by omega) hw).const_mul _).congr_of_eventuallyEq
      (eventually_of_mem (hop.mem_nhds hw) fun x hx => hd1 x hx)).deriv
  exact ⟨hd1 z hz, hd2 z hz, (((hasDerivAt_J_st 2 (by omega) hz).const_mul _).congr_of_eventuallyEq
    (eventually_of_mem (hop.mem_nhds hz) fun x hx => hd2 x hx)).deriv⟩

private lemma M_op_mul_eq_zero {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∉ U) {u v : ℂ → ℂ}
    (hu1 : ∀ z ∈ U, HasDerivAt u (deriv u z) z) (hu2 : ∀ z ∈ U, HasDerivAt (deriv u) (deriv (deriv u) z) z)
    (hv1 : ∀ z ∈ U, HasDerivAt v (deriv v z) z) (hv2 : ∀ z ∈ U, HasDerivAt (deriv v) (deriv (deriv v) z) z)
    (hode_u : ∀ z ∈ U, z * deriv (deriv u) z + deriv u z - z * u z = 0)
    (hode_v : ∀ z ∈ U, z * deriv (deriv v) z + deriv v z - z * v z = 0)
    {z : ℂ} (hz : z ∈ U) : M_op (fun w => u w * v w) z = 0 := by
  let y : ℂ → ℂ := fun w => u w * v w
  have hy1 : ∀ w ∈ U, HasDerivAt y (deriv u w * v w + u w * deriv v w) w := fun w hw => (hu1 w hw).mul (hv1 w hw)
  have hdy : ∀ w ∈ U, deriv y w = deriv u w * v w + u w * deriv v w := fun w hw => (hy1 w hw).deriv
  have hy2 : ∀ w ∈ U, HasDerivAt (deriv y)
      (deriv (deriv u) w * v w + 2 * deriv u w * deriv v w + u w * deriv (deriv v) w) w := fun w hw =>
    ((((hu2 w hw).mul (hv1 w hw)).add ((hu1 w hw).mul (hv2 w hw))).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hw) fun x hx => hdy x hx)).congr_deriv (by ring)
  have hdy2 : ∀ w ∈ U, deriv (deriv y) w =
      deriv (deriv u) w * v w + 2 * deriv u w * deriv v w + u w * deriv (deriv v) w := fun w hw => (hy2 w hw).deriv
  have hrel : ∀ w ∈ U, w * deriv (deriv y) w + deriv y w - 2 * w * y w = 2 * w * deriv u w * deriv v w := fun w hw => by
    rw [hdy2 w hw, hdy w hw]; linear_combination v w * hode_u w hw + u w * hode_v w hw
  have hdiff_lhs : HasDerivAt (fun w => w * deriv (deriv y) w + deriv y w - 2 * w * y w)
      (2 * deriv u z * deriv v z + 2 * z * deriv (deriv u) z * deriv v z + 2 * z * deriv u z * deriv (deriv v) z) z := by
    have h2w : HasDerivAt (fun w : ℂ => 2 * w) 2 z := by simpa using (hasDerivAt_id' z).const_mul (2 : ℂ)
    exact (((h2w.mul (hu2 z hz)).mul (hv2 z hz)).congr_deriv (by simp only [Pi.mul_apply]; ring)).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hz) fun w hw => hrel w hw)
  have h2wy : HasDerivAt (fun w => 2 * w * y w) (2 * y z + 2 * z * deriv y z) z := by
    have h2w : HasDerivAt (fun w : ℂ => 2 * w) 2 z := by simpa using (hasDerivAt_id' z).const_mul (2 : ℂ)
    exact (h2w.mul ((hy1 z hz).congr_deriv (hdy z hz).symm)).congr_deriv (by ring)
  have hdiff_d2y : DifferentiableAt ℂ (deriv (deriv y)) z := by
    have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
    have hsub : HasDerivAt (fun w => w * deriv (deriv y) w) _ z :=
      ((hdiff_lhs.sub ((hy2 z hz).congr_deriv (hdy2 z hz).symm)).add h2wy).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    exact ((hsub.div (hasDerivAt_id' z) hz0).congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_ne (x := (0 : ℂ))).mem_nhds hz0) fun _ hw => (mul_div_cancel_left₀ _ hw).symm)).differentiableAt
  have hdiff_lhs2 : HasDerivAt (fun w => w * deriv (deriv y) w + deriv y w - 2 * w * y w)
      (deriv (deriv y) z + z * deriv (deriv (deriv y)) z + deriv (deriv y) z - (2 * y z + 2 * z * deriv y z)) z :=
    ((((hasDerivAt_id' z).mul hdiff_d2y.hasDerivAt).add ((hy2 z hz).congr_deriv (hdy2 z hz).symm)).sub h2wy).congr_deriv
      (by ring)
  have heq := hdiff_lhs2.unique hdiff_lhs
  unfold M_op
  linear_combination z ^ 2 * heq + z * hrel z hz +
    2 * z ^ 2 * deriv v z * hode_u z hz + 2 * z ^ 2 * deriv u z * hode_v z hz - 2 * z ^ 3 * hdy z hz

private lemma K0C_sq_derivs {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (fun x => K0C x ^ 2) (deriv (fun x => K0C x ^ 2) w) w ∧
    HasDerivAt (deriv (fun x => K0C x ^ 2)) (deriv (deriv (fun x => K0C x ^ 2)) w) w ∧
    HasDerivAt (deriv (deriv (fun x => K0C x ^ 2))) (deriv (deriv (deriv (fun x => K0C x ^ 2))) w) w ∧
    M_op (fun x => K0C x ^ 2) w = 0 ∧
    deriv (fun x => K0C x ^ 2) w = 2 * K0C w * deriv K0C w ∧
    w * deriv (deriv (fun x => K0C x ^ 2)) w =
      2 * w * deriv K0C w ^ 2 + 2 * K0C w * (w * K0C w - deriv K0C w) := by
  have hop : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hK0 : ∀ x, 0 < x.re → HasDerivAt K0C (deriv K0C x) x := fun x hx =>
    (hasDerivAt_K0C hx).congr_deriv (deriv_K0C_eq_on hx).symm
  have hK1 : ∀ x, 0 < x.re → HasDerivAt (deriv K0C) (deriv (deriv K0C) x) x := fun x hx =>
    (hasDerivAt_deriv_K0C hx).congr_deriv (deriv_deriv_K0C_eq_on hx).symm
  have hK2 : HasDerivAt (deriv (deriv K0C)) (K0C_d 3 w) w :=
    (hasDerivAt_K0C_d 2 hw).congr_of_eventuallyEq
      (eventually_of_mem (hop.mem_nhds hw) fun u hu => deriv_deriv_K0C_eq_on hu)
  have hf_eq : (fun x => K0C x ^ 2) = (fun x => K0C x * K0C x) := funext fun x => sq _
  have hf1 : ∀ x, 0 < x.re → HasDerivAt (fun u => K0C u ^ 2) (2 * K0C x * deriv K0C x) x := fun x hx => by
    rw [hf_eq]; exact ((hK0 x hx).mul (hK0 x hx)).congr_deriv (by ring)
  have hdf1 : ∀ x, 0 < x.re → deriv (fun u => K0C u ^ 2) x = 2 * K0C x * deriv K0C x := fun x hx => (hf1 x hx).deriv
  have hf2 : ∀ x, 0 < x.re → HasDerivAt (deriv (fun u => K0C u ^ 2))
      (2 * deriv K0C x ^ 2 + 2 * K0C x * deriv (deriv K0C) x) x := fun x hx =>
    ((((hK0 x hx).const_mul (2 : ℂ)).mul (hK1 x hx)).congr_of_eventuallyEq
      (eventually_of_mem (hop.mem_nhds hx) fun u hu => hdf1 u hu)).congr_deriv (by ring)
  have hdf2 : ∀ x, 0 < x.re → deriv (deriv (fun u => K0C u ^ 2)) x =
      2 * deriv K0C x ^ 2 + 2 * K0C x * deriv (deriv K0C) x := fun x hx => (hf2 x hx).deriv
  have hf3 : DifferentiableAt ℂ (deriv (deriv (fun u => K0C u ^ 2))) w :=
    (((((hK1 w hw).pow 2).const_mul (2 : ℂ)).add (((hK0 w hw).const_mul (2 : ℂ)).mul hK2)).congr_of_eventuallyEq
      (eventually_of_mem (hop.mem_nhds hw) fun u hu => hdf2 u hu)).differentiableAt
  have hM : M_op (fun x => K0C x ^ 2) w = 0 := by
    rw [hf_eq]; exact M_op_mul_eq_zero hop (by simp) hK0 hK1 hK0 hK1 (fun _ hx => K0C_ode hx) (fun _ hx => K0C_ode hx) hw
  refine ⟨(hf1 w hw).congr_deriv (hdf1 w hw).symm, (hf2 w hw).congr_deriv (hdf2 w hw).symm,
    hf3.hasDerivAt, hM, hdf1 w hw, ?_⟩
  rw [hdf2 w hw]; linear_combination 2 * K0C w * K0C_ode hw

private lemma M_op_St_eq_zero {z : ℂ} (hz : 0 < z.im) : M_op St z = 0 := by
  obtain ⟨hd1, hd2, hd3⟩ := St_derivs hz
  unfold M_op; rw [St_eq_J_st, hd1, hd2, hd3]
  have h0 := integrableOn_J_st_integrand 0 hz; have h1 := integrableOn_J_st_integrand 1 hz
  have h2 := integrableOn_J_st_integrand 2 hz; have h3 := integrableOn_J_st_integrand 3 hz
  have hpull : z ^ 3 * (1 / ((π : ℂ) * I) * J_st 3 z) + 3 * z ^ 2 * (1 / ((π : ℂ) * I) * J_st 2 z) +
      z * (1 / ((π : ℂ) * I) * J_st 1 z) - 4 * z ^ 3 * (1 / ((π : ℂ) * I) * J_st 1 z) -
      4 * z ^ 2 * (1 / ((π : ℂ) * I) * J_st 0 z) =
      (1 / ((π : ℂ) * I)) * ∫ t in Ioi (0 : ℝ), ((besselK0 t ^ 2 : ℝ) : ℂ) *
        (z ^ 3 * hk 3 t z + 3 * z ^ 2 * hk 2 t z + z * hk 1 t z - 4 * z ^ 3 * hk 1 t z - 4 * z ^ 2 * hk 0 t z) := by
    rw [show z ^ 3 * (1 / ((π : ℂ) * I) * J_st 3 z) + 3 * z ^ 2 * (1 / ((π : ℂ) * I) * J_st 2 z) +
      z * (1 / ((π : ℂ) * I) * J_st 1 z) - 4 * z ^ 3 * (1 / ((π : ℂ) * I) * J_st 1 z) -
      4 * z ^ 2 * (1 / ((π : ℂ) * I) * J_st 0 z) =
      (1 / ((π : ℂ) * I)) * (z ^ 3 * J_st 3 z + 3 * z ^ 2 * J_st 2 z + (z - 4 * z ^ 3) * J_st 1 z -
        4 * z ^ 2 * J_st 0 z) by ring]; congr 1; unfold J_st
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    have ha1 : IntegrableOn (fun t : ℝ => z ^ 3 * (((besselK0 t ^ 2 : ℝ) : ℂ) * hk 3 t z) +
        3 * z ^ 2 * (((besselK0 t ^ 2 : ℝ) : ℂ) * hk 2 t z)) (Ioi 0) :=
      (h3.const_mul (z ^ 3)).add (h2.const_mul (3 * z ^ 2))
    have ha2 : IntegrableOn (fun t : ℝ => (z ^ 3 * (((besselK0 t ^ 2 : ℝ) : ℂ) * hk 3 t z) +
        3 * z ^ 2 * (((besselK0 t ^ 2 : ℝ) : ℂ) * hk 2 t z)) +
        (z - 4 * z ^ 3) * (((besselK0 t ^ 2 : ℝ) : ℂ) * hk 1 t z)) (Ioi 0) :=
      ha1.add (h1.const_mul (z - 4 * z ^ 3))
    rw [← integral_add (h3.const_mul _) (h2.const_mul _), ← integral_add ha1 (h1.const_mul _),
      ← integral_sub ha2 (h0.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  rw [hpull]
  suffices hint0 : (∫ t in Ioi (0 : ℝ), ((besselK0 t ^ 2 : ℝ) : ℂ) *
      (z ^ 3 * hk 3 t z + 3 * z ^ 2 * hk 2 t z + z * hk 1 t z - 4 * z ^ 3 * hk 1 t z - 4 * z ^ 2 * hk 0 t z)) = 0 by
    rw [hint0, mul_zero]
  let f : ℂ → ℂ := fun w => K0C w ^ 2
  let ht0 : ℝ → ℂ := fun t => 2 * z / ((t : ℂ) ^ 2 - z ^ 2)
  let ht1 : ℝ → ℂ := fun t => -4 * (t : ℂ) * z / ((t : ℂ) ^ 2 - z ^ 2) ^ 2
  let ht2 : ℝ → ℂ := fun t => 4 * z * (3 * (t : ℂ) ^ 2 + z ^ 2) / ((t : ℂ) ^ 2 - z ^ 2) ^ 3
  let ht3 : ℝ → ℂ := fun t => -48 * (t : ℂ) * z * ((t : ℂ) ^ 2 + z ^ 2) / ((t : ℂ) ^ 2 - z ^ 2) ^ 4
  let B : ℝ → ℂ := fun t => -(t : ℂ) ^ 3 * f (t : ℂ) * ht2 t + (t : ℂ) ^ 3 * deriv f (t : ℂ) * ht1 t -
    (t : ℂ) ^ 3 * deriv (deriv f) (t : ℂ) * ht0 t - 3 * (t : ℂ) ^ 2 * f (t : ℂ) * ht1 t -
    (t : ℂ) * f (t : ℂ) * ht0 t + 4 * (t : ℂ) ^ 3 * f (t : ℂ) * ht0 t
  have hB_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt B (((besselK0 t ^ 2 : ℝ) : ℂ) *
      (z ^ 3 * hk 3 t z + 3 * z ^ 2 * hk 2 t z + z * hk 1 t z - 4 * z ^ 3 * hk 1 t z - 4 * z ^ 2 * hk 0 t z)) t := by
    intro t ht
    obtain ⟨hf1, hf2, hf3, hMf, _, _⟩ := K0C_sq_derivs (by simpa using ht : 0 < ((t : ℂ)).re)
    have hd := sq_sub_sq_ne_zero hz t
    have htc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by simpa using (hasDerivAt_id' t).ofReal_comp
    have ht2d : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (t : ℂ)) t :=
      ((htc.mul htc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply, sq])).congr_deriv (by ring)
    have ht3d : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 3) (3 * (t : ℂ) ^ 2) t :=
      (((htc.mul htc).mul htc).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply]; ring)).congr_deriv (by simp only [Pi.mul_apply]; ring)
    have hden : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2 - z ^ 2) (2 * (t : ℂ)) t :=
      (ht2d.sub (hasDerivAt_const t (z ^ 2))).congr_deriv (by ring)
    have hden2 : HasDerivAt (fun x : ℝ => ((x : ℂ) ^ 2 - z ^ 2) ^ 2) (2 * ((t : ℂ) ^ 2 - z ^ 2) * (2 * (t : ℂ))) t :=
      ((hden.mul hden).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply, sq])).congr_deriv (by ring)
    have hden3 : HasDerivAt (fun x : ℝ => ((x : ℂ) ^ 2 - z ^ 2) ^ 3) (3 * ((t : ℂ) ^ 2 - z ^ 2) ^ 2 * (2 * (t : ℂ))) t :=
      (((hden.mul hden).mul hden).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply]; ring)).congr_deriv (by simp only [Pi.mul_apply]; ring)
    have hh0 : HasDerivAt ht0 (ht1 t) t := ((hasDerivAt_const t (2 * z)).div hden hd).congr_deriv (by simp only [ht1]; field_simp; ring)
    have hh1 : HasDerivAt ht1 (ht2 t) t :=
      (((htc.const_mul (-4 : ℂ)).mul_const z).div hden2 (pow_ne_zero 2 hd)).congr_deriv
        (by simp only [ht2]; field_simp; ring)
    have hh2 : HasDerivAt ht2 (ht3 t) t :=
      ((((ht2d.const_mul (3 : ℂ)).add (hasDerivAt_const t (z ^ 2))).const_mul (4 * z)).div
        hden3 (pow_ne_zero 3 hd)).congr_deriv (by simp only [ht3, Pi.add_apply]; field_simp; ring)
    have hf0r : HasDerivAt (fun x : ℝ => f (x : ℂ)) (deriv f (t : ℂ)) t := by simpa using hf1.comp_ofReal
    have hf1r : HasDerivAt (fun x : ℝ => deriv f (x : ℂ)) (deriv (deriv f) (t : ℂ)) t := by simpa using hf2.comp_ofReal
    have hf2r : HasDerivAt (fun x : ℝ => deriv (deriv f) (x : ℂ)) (deriv (deriv (deriv f)) (t : ℂ)) t := by simpa using hf3.comp_ofReal
    have hB_raw := ((((((ht3d.neg.mul hf0r).mul hh2).add ((ht3d.mul hf1r).mul hh1)).sub
      ((ht3d.mul hf2r).mul hh0)).sub (((ht2d.const_mul (3 : ℂ)).mul hf0r).mul hh1)).sub
      ((htc.mul hf0r).mul hh0)).add (((ht3d.const_mul (4 : ℂ)).mul hf0r).mul hh0)
    refine hB_raw.congr_deriv ?_
    have hadj : z ^ 3 * hk 3 t z + 3 * z ^ 2 * hk 2 t z + z * hk 1 t z - 4 * z ^ 3 * hk 1 t z - 4 * z ^ 2 * hk 0 t z =
        -((t : ℂ) ^ 3 * ht3 t + 6 * (t : ℂ) ^ 2 * ht2 t + 7 * (t : ℂ) * ht1 t + ht0 t) +
          4 * (t : ℂ) ^ 3 * ht1 t + 8 * (t : ℂ) ^ 2 * ht0 t := by simp only [hk, ht0, ht1, ht2, ht3]; field_simp; ring
    rw [hadj, show ((besselK0 t ^ 2 : ℝ) : ℂ) = f (t : ℂ) by simp only [f, K0C_ofReal ht, Complex.ofReal_pow]]
    unfold M_op at hMf; simp only [Pi.mul_apply, Pi.neg_apply]
    linear_combination -ht0 t * hMf
  have hint_B' : IntegrableOn (fun t : ℝ => ((besselK0 t ^ 2 : ℝ) : ℂ) *
      (z ^ 3 * hk 3 t z + 3 * z ^ 2 * hk 2 t z + z * hk 1 t z - 4 * z ^ 3 * hk 1 t z - 4 * z ^ 2 * hk 0 t z)) (Ioi 0) :=
    ((((h3.const_mul (z ^ 3)).add (h2.const_mul (3 * z ^ 2))).add (h1.const_mul (z - 4 * z ^ 3))).sub
      (h0.const_mul (4 * z ^ 2))).congr (ae_of_all _ fun _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  -- B(t) → 0 as t → 0^+
  have hB_zero : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have ht_id : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hht0 : Tendsto ht0 (𝓝[>] 0) (𝓝 (ht0 0)) := ((continuous_const.div (by fun_prop) (sq_sub_sq_ne_zero hz)).tendsto 0).mono_left nhdsWithin_le_nhds
    have hht1 : Tendsto ht1 (𝓝[>] 0) (𝓝 (ht1 0)) := (((by fun_prop : Continuous fun t : ℝ => -4 * (t : ℂ) * z).div
      (by fun_prop) (fun t => pow_ne_zero 2 (sq_sub_sq_ne_zero hz t))).tendsto 0).mono_left nhdsWithin_le_nhds
    have hht2 : Tendsto ht2 (𝓝[>] 0) (𝓝 (ht2 0)) := (((by fun_prop : Continuous fun t : ℝ => 4 * z * (3 * (t : ℂ) ^ 2 + z ^ 2)).div
      (by fun_prop) (fun t => pow_ne_zero 3 (sq_sub_sq_ne_zero hz t))).tendsto 0).mono_left nhdsWithin_le_nhds
    have htK2 : Tendsto (fun t : ℝ => (t : ℂ) * K0C (t : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : Tendsto (fun t : ℝ => (-(Real.log t * t ^ ((1 : ℝ) / 2)) + 3 * t ^ ((1 : ℝ) / 2)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hr : Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (Real.continuousAt_rpow_const (0 : ℝ) ((1 : ℝ) / 2) (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using (((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).neg).add (hr.const_mul 3)).pow 2
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hsq
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le, K0C_ofReal ht.1,
        Complex.norm_real, Real.norm_of_nonneg (besselK0_nonneg t)]
      have hle := besselK0_le_max_log ht.1; rw [max_eq_left (by linarith [Real.log_neg ht.1 ht.2])] at hle
      have hrt : t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) = t := by rw [← Real.rpow_add ht.1]; norm_num
      calc t * besselK0 t ^ 2 = (t ^ ((1 : ℝ) / 2) * besselK0 t) ^ 2 := by rw [mul_pow, sq (t ^ ((1 : ℝ) / 2)), hrt]
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ht.1.le _) (besselK0_nonneg t))
            (by linarith [mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.1.le ((1 : ℝ) / 2))]) 2
    have htdK : Tendsto (fun t : ℝ => (t : ℂ) * deriv K0C (t : ℂ)) (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using tendsto_neg_mul_deriv_K0C_zero.neg
    have hlim : Tendsto (fun t : ℝ =>
        -(t : ℂ) ^ 2 * ((t : ℂ) * K0C (t : ℂ) ^ 2) * ht2 t +
        2 * (t : ℂ) * ((t : ℂ) * K0C (t : ℂ)) * ((t : ℂ) * deriv K0C (t : ℂ)) * ht1 t -
        (2 * (t : ℂ) * ((t : ℂ) * deriv K0C (t : ℂ)) ^ 2 +
          2 * ((t : ℂ) * K0C (t : ℂ)) * ((t : ℂ) * ((t : ℂ) * K0C (t : ℂ)) - (t : ℂ) * deriv K0C (t : ℂ))) * ht0 t -
        3 * (t : ℂ) * ((t : ℂ) * K0C (t : ℂ) ^ 2) * ht1 t -
        ((t : ℂ) * K0C (t : ℂ) ^ 2) * ht0 t + 4 * (t : ℂ) ^ 2 * ((t : ℂ) * K0C (t : ℂ) ^ 2) * ht0 t)
        (𝓝[>] 0) (𝓝 0) := by
      have p1 := (((ht_id.pow 2).neg).mul htK2).mul hht2
      have p2 := ((((ht_id.const_mul (2 : ℂ)).mul tendsto_mul_K0C_zero).mul htdK).mul hht1)
      have p3 := ((((ht_id.const_mul (2 : ℂ)).mul (htdK.pow 2)).add
        ((tendsto_mul_K0C_zero.const_mul (2 : ℂ)).mul ((ht_id.mul tendsto_mul_K0C_zero).sub htdK))).mul hht0)
      have p4 := ((ht_id.const_mul (3 : ℂ)).mul htK2).mul hht1
      have p5 := htK2.mul hht0
      have p6 := (((ht_id.pow 2).const_mul (4 : ℂ)).mul htK2).mul hht0
      simpa using ((((p1.add p2).sub p3).sub p4).sub p5).add p6
    refine hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
    obtain ⟨_, _, _, _, hdf1, hdf2⟩ := K0C_sq_derivs (by simpa using ht : 0 < ((t : ℂ)).re)
    have hkey : (t : ℂ) ^ 3 * deriv (deriv f) (t : ℂ) =
        2 * (t : ℂ) * ((t : ℂ) * deriv K0C (t : ℂ)) ^ 2 +
          2 * ((t : ℂ) * K0C (t : ℂ)) * ((t : ℂ) * ((t : ℂ) * K0C (t : ℂ)) - (t : ℂ) * deriv K0C (t : ℂ)) := by
      linear_combination (t : ℂ) ^ 2 * hdf2
    simp only [B, f] at *; rw [hdf1, hkey]; ring
  -- B(t) → 0 as t → +∞ (each ht_i → 0 and t^k * f^(m) → 0)
  have hB_top : Tendsto B atTop (𝓝 0) := by
    obtain ⟨c, hc, hge⟩ := sq_sub_sq_norm_ge hz
    have hball : z ∈ Metric.ball z (z.im / 2) := Metric.mem_ball_self (by linarith)
    have hht_lim : Tendsto ht0 atTop (𝓝 0) ∧ Tendsto ht1 atTop (𝓝 0) ∧ Tendsto ht2 atTop (𝓝 0) := by
      have hden_top : Tendsto (fun t : ℝ => t ^ 2 + 1) atTop atTop :=
        tendsto_atTop_mono (fun t : ℝ => show t ≤ t ^ 2 + 1 by nlinarith [sq_nonneg (t - 1 / 2)]) tendsto_id
      have h0 : Tendsto ht0 atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
          ((tendsto_const_nhds (x := 2 * ‖z‖)).div_atTop (hden_top.const_mul_atTop hc))
        simp only [ht0, norm_div, norm_mul, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hge z hball t)
      have h1 : Tendsto ht1 atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
          ((tendsto_const_nhds (x := 4 * ‖z‖)).div_atTop (hden_top.const_mul_atTop (pow_pos hc 2)))
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp only [ht1, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg ht]
        have hd := pow_le_pow_left₀ (by positivity) (hge z hball t) 2
        rw [mul_pow] at hd
        calc 4 * t * ‖z‖ / ‖(t : ℂ) ^ 2 - z ^ 2‖ ^ 2
            ≤ 4 * (t ^ 2 + 1) * ‖z‖ / (c ^ 2 * (t ^ 2 + 1) ^ 2) :=
              div_le_div₀ (by positivity) (by nlinarith [norm_nonneg z, sq_nonneg (t - 1)]) (by positivity) hd
          _ = 4 * ‖z‖ / (c ^ 2 * (t ^ 2 + 1)) := by have : t ^ 2 + 1 ≠ 0 := (by positivity); field_simp
      have h2 : Tendsto ht2 atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
          ((tendsto_const_nhds (x := 4 * ‖z‖ * (3 + ‖z‖ ^ 2))).div_atTop (hden_top.const_mul_atTop (pow_pos hc 3)))
        simp only [ht2, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
        have hd := pow_le_pow_left₀ (by positivity) (hge z hball t) 3; rw [mul_pow] at hd
        have hn : ‖3 * (t : ℂ) ^ 2 + z ^ 2‖ ≤ (3 + ‖z‖ ^ 2) * (t ^ 2 + 1) ^ 2 := by
          have h1 : ‖3 * (t : ℂ) ^ 2 + z ^ 2‖ ≤ 3 * t ^ 2 + ‖z‖ ^ 2 :=
            (norm_add_le (3 * (t : ℂ) ^ 2) (z ^ 2)).trans (by simp [sq_abs])
          have h2 : 3 * t ^ 2 + ‖z‖ ^ 2 ≤ (3 + ‖z‖ ^ 2) * (t ^ 2 + 1) := by nlinarith
          have h3 : t ^ 2 + 1 ≤ (t ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg t]
          nlinarith [show 0 ≤ 3 + ‖z‖ ^ 2 by positivity]
        calc 4 * ‖z‖ * ‖3 * (t : ℂ) ^ 2 + z ^ 2‖ / ‖(t : ℂ) ^ 2 - z ^ 2‖ ^ 3
            ≤ 4 * ‖z‖ * ((3 + ‖z‖ ^ 2) * (t ^ 2 + 1) ^ 2) / (c ^ 3 * (t ^ 2 + 1) ^ 3) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity) hd
          _ = 4 * ‖z‖ * (3 + ‖z‖ ^ 2) / (c ^ 3 * (t ^ 2 + 1)) := by have : t ^ 2 + 1 ≠ 0 := (by positivity); field_simp
      exact ⟨h0, h1, h2⟩
    have hK_pow : ∀ m : ℕ, Tendsto (fun t : ℝ => (t : ℂ) ^ m * K0C (t : ℂ)) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ => (t : ℂ) ^ m * deriv K0C (t : ℂ)) atTop (𝓝 0) := fun m => by
      have hsub : ∀ C : ℝ, Tendsto (fun t : ℝ => C * (t ^ m * Real.exp (-t / 2))) atTop (𝓝 0) := fun C => by
        have h1 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul (C * 2 ^ m)
        rw [mul_zero] at h1
        refine h1.congr fun t => ?_
        simp only [Function.comp_apply, id_eq]
        rw [mul_pow, show C * 2 ^ m * ((1 / 2) ^ m * t ^ m * Real.exp (-(1 / 2 * t))) =
          C * ((2 * (1 / 2)) ^ m * t ^ m * Real.exp (-t / 2)) by rw [mul_pow]; ring_nf]
        norm_num
      refine ⟨?_, ?_⟩
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (hsub 4)
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          K0C_ofReal (by linarith), Complex.norm_real, Real.norm_of_nonneg (besselK0_nonneg t)]
        have hexp : Real.exp (-t) ≤ Real.exp (-t / 2) := Real.exp_le_exp.mpr (by linarith)
        have hK : besselK0 t ≤ 4 * Real.exp (-t / 2) := (besselK0_le_exp_of_ge_one ht).trans (by linarith)
        have := mul_le_mul_of_nonneg_left hK (pow_nonneg (by linarith : (0 : ℝ) ≤ t) m); linarith
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (hsub 8)
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hK := deriv_K0C_norm_le_exp (z := (t : ℂ)) (by simpa using ht)
        simp only [Complex.ofReal_re] at hK
        have := mul_le_mul_of_nonneg_left hK (pow_nonneg (by linarith : (0 : ℝ) ≤ t) m); linarith
    have hK0_0 := (hK_pow 0).1; simp only [pow_zero, one_mul] at hK0_0
    have hK3 := (hK_pow 3).1; have hK2 := (hK_pow 2).1; have hK1 := (hK_pow 1).1; simp only [pow_one] at hK1
    have hdK3 := (hK_pow 3).2; have hdK0 := (hK_pow 0).2; simp only [pow_zero, one_mul] at hdK0
    have hlim : Tendsto (fun t : ℝ =>
        -((t : ℂ) ^ 3 * K0C (t : ℂ)) * K0C (t : ℂ) * ht2 t +
        2 * ((t : ℂ) ^ 3 * K0C (t : ℂ)) * deriv K0C (t : ℂ) * ht1 t -
        (2 * ((t : ℂ) ^ 3 * deriv K0C (t : ℂ)) * deriv K0C (t : ℂ) +
          2 * ((t : ℂ) ^ 3 * K0C (t : ℂ)) * K0C (t : ℂ) - 2 * ((t : ℂ) ^ 2 * K0C (t : ℂ)) * deriv K0C (t : ℂ)) * ht0 t -
        3 * ((t : ℂ) ^ 2 * K0C (t : ℂ)) * K0C (t : ℂ) * ht1 t -
        ((t : ℂ) * K0C (t : ℂ)) * K0C (t : ℂ) * ht0 t +
        4 * ((t : ℂ) ^ 3 * K0C (t : ℂ)) * K0C (t : ℂ) * ht0 t) atTop (𝓝 0) := by
      have p1 := ((hK3.neg).mul hK0_0).mul hht_lim.2.2
      have p2 := ((hK3.const_mul (2 : ℂ)).mul hdK0).mul hht_lim.2.1
      have p3 := ((((hdK3.const_mul (2 : ℂ)).mul hdK0).add ((hK3.const_mul (2 : ℂ)).mul hK0_0)).sub
        ((hK2.const_mul (2 : ℂ)).mul hdK0)).mul hht_lim.1
      have p4 := ((hK2.const_mul (3 : ℂ)).mul hK0_0).mul hht_lim.2.1
      have p5 := (hK1.mul hK0_0).mul hht_lim.1
      have p6 := ((hK3.const_mul (4 : ℂ)).mul hK0_0).mul hht_lim.1
      simpa using ((((p1.add p2).sub p3).sub p4).sub p5).add p6
    refine hlim.congr' (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun t ht => ?_)
    obtain ⟨_, _, _, _, hdf1, hdf2⟩ := K0C_sq_derivs (by simpa using ht : 0 < ((t : ℂ)).re)
    have hkey : (t : ℂ) ^ 3 * deriv (deriv f) (t : ℂ) =
        2 * ((t : ℂ) ^ 3 * deriv K0C (t : ℂ)) * deriv K0C (t : ℂ) +
          2 * ((t : ℂ) ^ 3 * K0C (t : ℂ)) * K0C (t : ℂ) - 2 * ((t : ℂ) ^ 2 * K0C (t : ℂ)) * deriv K0C (t : ℂ) := by
      linear_combination (t : ℂ) ^ 2 * hdf2
    simp only [B, f] at *; rw [hdf1, hkey]; ring
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto_Ioi hB_deriv hint_B' hB_zero hB_top

private def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℂ) : ℂ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

private lemma St_eq_lincomb :
    ∃ c₁ c₂ c₃ : ℂ, ∀ z : ℂ, 0 < z.re → 0 < z.im →
      St z = c₁ * I0C z ^ 2 + c₂ * (I0C z * K0C z) + c₃ * K0C z ^ 2 := by
  let Q : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}
  have hQ_open : IsOpen Q := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hQ_conv : Convex ℝ Q := fun x hx y hy a b ha hb hab => by
    simp only [Q, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | _
    · rw [zero_add] at hab; subst hab; simpa using hy
    · exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  let y1 : ℂ → ℂ := fun z => I0C z ^ 2
  let y2 : ℂ → ℂ := fun z => I0C z * K0C z
  let y3 : ℂ → ℂ := fun z => K0C z ^ 2
  let D : ℂ → ℂ := fun z => det3 (y1 z) (y2 z) (y3 z) (deriv y1 z) (deriv y2 z) (deriv y3 z)
    (deriv (deriv y1) z) (deriv (deriv y2) z) (deriv (deriv y3) z)
  have hI0 : ∀ z ∈ Q, HasDerivAt I0C (deriv I0C z) z := fun z _ => (hasDerivAt_I0C z).congr_deriv (congrFun deriv_I0C_eq.symm z)
  have hI1 : ∀ z ∈ Q, HasDerivAt (deriv I0C) (deriv (deriv I0C) z) z := fun z _ => by rw [deriv_deriv_I0C_eq, deriv_I0C_eq]; exact hasDerivAt_I0C_d1 z
  have hK0 : ∀ z ∈ Q, HasDerivAt K0C (deriv K0C z) z := fun z hz => (hasDerivAt_K0C hz.1).congr_deriv (deriv_K0C_eq_on hz.1).symm
  have hK1 : ∀ z ∈ Q, HasDerivAt (deriv K0C) (deriv (deriv K0C) z) z := fun z hz => (hasDerivAt_deriv_K0C hz.1).congr_deriv (deriv_deriv_K0C_eq_on hz.1).symm
  have hD_ne : ∀ z ∈ Q, D z ≠ 0 := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by simp [Q, h] at hz
    have hdm : ∀ {u v : ℂ → ℂ}, (∀ w ∈ Q, HasDerivAt u (deriv u w) w) → (∀ w ∈ Q, HasDerivAt (deriv u) (deriv (deriv u) w) w) →
        (∀ w ∈ Q, HasDerivAt v (deriv v w) w) → (∀ w ∈ Q, HasDerivAt (deriv v) (deriv (deriv v) w) w) →
        deriv (fun w => u w * v w) z = deriv u z * v z + u z * deriv v z ∧
        deriv (deriv (fun w => u w * v w)) z = deriv (deriv u) z * v z + 2 * deriv u z * deriv v z + u z * deriv (deriv v) z := by
      intro u v hu0 hu1 hv0 hv1
      have h1 : ∀ w ∈ Q, deriv (fun x => u x * v x) w = deriv u w * v w + u w * deriv v w := fun w hw => ((hu0 w hw).mul (hv0 w hw)).deriv
      exact ⟨h1 z hz, ((((hu1 z hz).mul (hv0 z hz)).add ((hu0 z hz).mul (hv1 z hz))).congr_of_eventuallyEq
        (eventually_of_mem (hQ_open.mem_nhds hz) fun w hw => h1 w hw)).congr_deriv (by ring) |>.deriv⟩
    have hy1_eq : y1 = fun w => I0C w * I0C w := funext fun _ => sq _
    have hy3_eq : y3 = fun w => K0C w * K0C w := funext fun _ => sq _
    have h1 := hdm hI0 hI1 hI0 hI1; have h2 := hdm hI0 hI1 hK0 hK1; have h3 := hdm hK0 hK1 hK0 hK1
    have hI2 : deriv (deriv I0C) z = I0C z - deriv I0C z / z := by
      rw [eq_sub_iff_add_eq, ← mul_right_inj' hz0]; field_simp; linear_combination I0C_ode z
    have hK2 : deriv (deriv K0C) z = K0C z - deriv K0C z / z := by
      rw [eq_sub_iff_add_eq, ← mul_right_inj' hz0]; field_simp; linear_combination K0C_ode hz.1
    have hDval : D z = -2 / z ^ 3 := by
      simp only [D, det3]; rw [hy1_eq, hy3_eq, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hI2, hK2]
      have hW3 : (deriv I0C z * K0C z - I0C z * deriv K0C z) ^ 3 = 1 / z ^ 3 := by
        rw [wronskian_eq hz.1, one_div, inv_pow, one_div]
      calc _ = -2 * (deriv I0C z * K0C z - I0C z * deriv K0C z) ^ 3 := by field_simp; ring
        _ = -2 / z ^ 3 := by rw [hW3]; ring
    rw [hDval]; exact div_ne_zero (by norm_num) (pow_ne_zero 3 hz0)
  let c1 : ℂ → ℂ := fun z => det3 (St z) (y2 z) (y3 z) (deriv St z) (deriv y2 z) (deriv y3 z)
    (deriv (deriv St) z) (deriv (deriv y2) z) (deriv (deriv y3) z) / D z
  let c2 : ℂ → ℂ := fun z => det3 (y1 z) (St z) (y3 z) (deriv y1 z) (deriv St z) (deriv y3 z)
    (deriv (deriv y1) z) (deriv (deriv St) z) (deriv (deriv y3) z) / D z
  let c3 : ℂ → ℂ := fun z => det3 (y1 z) (y2 z) (St z) (deriv y1 z) (deriv y2 z) (deriv St z)
    (deriv (deriv y1) z) (deriv (deriv y2) z) (deriv (deriv St) z) / D z
  have hcramer : ∀ z ∈ Q, c1 z * y1 z + c2 z * y2 z + c3 z * y3 z = St z ∧
      c1 z * deriv y1 z + c2 z * deriv y2 z + c3 z * deriv y3 z = deriv St z ∧
      c1 z * deriv (deriv y1) z + c2 z * deriv (deriv y2) z + c3 z * deriv (deriv y3) z = deriv (deriv St) z := by
    intro z hz; have hDn := hD_ne z hz
    refine ⟨?_, ?_, ?_⟩ <;> (rw [← mul_right_inj' hDn]; simp only [c1, c2, c3]; field_simp; simp only [D, det3]; ring)
  have hSt_d3 : ∀ z ∈ Q, DifferentiableAt ℂ St z ∧ DifferentiableAt ℂ (deriv St) z ∧ DifferentiableAt ℂ (deriv (deriv St)) z := by
    intro z hz; have hop : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    exact ⟨(((hasDerivAt_J_st 0 (by omega) hz.2).const_mul _).congr_of_eventuallyEq (Filter.Eventually.of_forall St_eq_J_st)).differentiableAt,
      (((hasDerivAt_J_st 1 (by omega) hz.2).const_mul _).congr_of_eventuallyEq (eventually_of_mem (hop.mem_nhds hz.2) fun _ hw => (St_derivs hw).1)).differentiableAt,
      (((hasDerivAt_J_st 2 (by omega) hz.2).const_mul _).congr_of_eventuallyEq (eventually_of_mem (hop.mem_nhds hz.2) fun _ hw => (St_derivs hw).2.1)).differentiableAt⟩
  have hmul_d3 : ∀ {u v : ℂ → ℂ},
      (∀ z ∈ Q, HasDerivAt u (deriv u z) z) → (∀ z ∈ Q, HasDerivAt (deriv u) (deriv (deriv u) z) z) → (∀ z ∈ Q, DifferentiableAt ℂ (deriv (deriv u)) z) →
      (∀ z ∈ Q, HasDerivAt v (deriv v z) z) → (∀ z ∈ Q, HasDerivAt (deriv v) (deriv (deriv v) z) z) → (∀ z ∈ Q, DifferentiableAt ℂ (deriv (deriv v)) z) →
      ∀ z ∈ Q, DifferentiableAt ℂ (fun w => u w * v w) z ∧ DifferentiableAt ℂ (deriv (fun w => u w * v w)) z ∧
        DifferentiableAt ℂ (deriv (deriv (fun w => u w * v w))) z := by
    intro u v hu0 hu1 hu2 hv0 hv1 hv2 z hz
    have h1 : ∀ w ∈ Q, HasDerivAt (fun x => u x * v x) (deriv u w * v w + u w * deriv v w) w := fun w hw => (hu0 w hw).mul (hv0 w hw)
    have h2 : ∀ w ∈ Q, HasDerivAt (deriv (fun x => u x * v x))
        (deriv (deriv u) w * v w + 2 * deriv u w * deriv v w + u w * deriv (deriv v) w) w := fun w hw =>
      ((((hu1 w hw).mul (hv0 w hw)).add ((hu0 w hw).mul (hv1 w hw))).congr_of_eventuallyEq
        (eventually_of_mem (hQ_open.mem_nhds hw) fun x hx => (h1 x hx).deriv)).congr_deriv (by ring)
    exact ⟨(h1 z hz).differentiableAt, (h2 z hz).differentiableAt,
      ((((hu2 z hz).mul (hv0 z hz).differentiableAt).add (((hu1 z hz).differentiableAt.const_mul (2 : ℂ)).mul (hv1 z hz).differentiableAt)).add
        ((hu0 z hz).differentiableAt.mul (hv2 z hz))).congr_of_eventuallyEq
        (eventually_of_mem (hQ_open.mem_nhds hz) fun w hw => (h2 w hw).deriv)⟩
  have hI2_d : ∀ z ∈ Q, DifferentiableAt ℂ (deriv (deriv I0C)) z := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by simp [Q, h] at hz
    exact ((hI0 z hz).differentiableAt.sub ((hI1 z hz).differentiableAt.div differentiableAt_id hz0)).congr_of_eventuallyEq
      (eventually_of_mem (hQ_open.mem_nhds hz) fun w hw => by
        have hw0 : w ≠ 0 := fun h => by simp [Q, h] at hw
        simp only [Pi.sub_apply, Pi.div_apply, id_eq]; rw [eq_sub_iff_add_eq, ← mul_right_inj' hw0]; field_simp; linear_combination I0C_ode w)
  have hK2_d : ∀ z ∈ Q, DifferentiableAt ℂ (deriv (deriv K0C)) z := fun z hz =>
    ((hasDerivAt_K0C_d 2 hz.1).congr_of_eventuallyEq (eventually_of_mem (hQ_open.mem_nhds hz) fun _ hw => deriv_deriv_K0C_eq_on hw.1)).differentiableAt
  have hy1_d3 : ∀ z ∈ Q, DifferentiableAt ℂ y1 z ∧ DifferentiableAt ℂ (deriv y1) z ∧ DifferentiableAt ℂ (deriv (deriv y1)) z := by
    rw [show y1 = fun w => I0C w * I0C w from funext fun _ => sq _]; exact hmul_d3 hI0 hI1 hI2_d hI0 hI1 hI2_d
  have hy2_d3 : ∀ z ∈ Q, DifferentiableAt ℂ y2 z ∧ DifferentiableAt ℂ (deriv y2) z ∧ DifferentiableAt ℂ (deriv (deriv y2)) z :=
    hmul_d3 hI0 hI1 hI2_d hK0 hK1 hK2_d
  have hy3_d3 : ∀ z ∈ Q, DifferentiableAt ℂ y3 z ∧ DifferentiableAt ℂ (deriv y3) z ∧ DifferentiableAt ℂ (deriv (deriv y3)) z := by
    rw [show y3 = fun w => K0C w * K0C w from funext fun _ => sq _]; exact hmul_d3 hK0 hK1 hK2_d hK0 hK1 hK2_d
  have hdet_d : ∀ {f1 f2 f3 : ℂ → ℂ},
      (∀ z ∈ Q, DifferentiableAt ℂ f1 z ∧ DifferentiableAt ℂ (deriv f1) z ∧ DifferentiableAt ℂ (deriv (deriv f1)) z) →
      (∀ z ∈ Q, DifferentiableAt ℂ f2 z ∧ DifferentiableAt ℂ (deriv f2) z ∧ DifferentiableAt ℂ (deriv (deriv f2)) z) →
      (∀ z ∈ Q, DifferentiableAt ℂ f3 z ∧ DifferentiableAt ℂ (deriv f3) z ∧ DifferentiableAt ℂ (deriv (deriv f3)) z) →
      ∀ z ∈ Q, DifferentiableAt ℂ (fun w => det3 (f1 w) (f2 w) (f3 w) (deriv f1 w) (deriv f2 w) (deriv f3 w)
        (deriv (deriv f1) w) (deriv (deriv f2) w) (deriv (deriv f3) w)) z := fun hf1 hf2 hf3 z hz => by
    obtain ⟨a1, b1, c1'⟩ := hf1 z hz; obtain ⟨a2, b2, c2'⟩ := hf2 z hz; obtain ⟨a3, b3, c3'⟩ := hf3 z hz
    unfold det3; exact ((a1.mul ((b2.mul c3').sub (b3.mul c2'))).sub (a2.mul ((b1.mul c3').sub (b3.mul c1')))).add (a3.mul ((b1.mul c2').sub (b2.mul c1')))
  have hc_zero : ∀ z ∈ Q, HasDerivAt c1 0 z ∧ HasDerivAt c2 0 z ∧ HasDerivAt c3 0 z := by
    intro z hz
    have hDd : DifferentiableAt ℂ D z := hdet_d hy1_d3 hy2_d3 hy3_d3 z hz
    have hc1d : DifferentiableAt ℂ c1 z := (hdet_d hSt_d3 hy2_d3 hy3_d3 z hz).div hDd (hD_ne z hz)
    have hc2d : DifferentiableAt ℂ c2 z := (hdet_d hy1_d3 hSt_d3 hy3_d3 z hz).div hDd (hD_ne z hz)
    have hc3d : DifferentiableAt ℂ c3 z := (hdet_d hy1_d3 hy2_d3 hSt_d3 z hz).div hDd (hD_ne z hz)
    have heq1 : deriv c1 z * y1 z + deriv c2 z * y2 z + deriv c3 z * y3 z = 0 := by
      have hu := ((((hc1d.hasDerivAt.mul (hy1_d3 z hz).1.hasDerivAt).add (hc2d.hasDerivAt.mul (hy2_d3 z hz).1.hasDerivAt)).add
        (hc3d.hasDerivAt.mul (hy3_d3 z hz).1.hasDerivAt)).congr_of_eventuallyEq
        (eventually_of_mem (hQ_open.mem_nhds hz) fun w hw => (hcramer w hw).1.symm)).unique (hSt_d3 z hz).1.hasDerivAt
      linear_combination hu - (hcramer z hz).2.1
    have heq2 : deriv c1 z * deriv y1 z + deriv c2 z * deriv y2 z + deriv c3 z * deriv y3 z = 0 := by
      have hu := ((((hc1d.hasDerivAt.mul (hy1_d3 z hz).2.1.hasDerivAt).add (hc2d.hasDerivAt.mul (hy2_d3 z hz).2.1.hasDerivAt)).add
        (hc3d.hasDerivAt.mul (hy3_d3 z hz).2.1.hasDerivAt)).congr_of_eventuallyEq
        (eventually_of_mem (hQ_open.mem_nhds hz) fun w hw => (hcramer w hw).2.1.symm)).unique (hSt_d3 z hz).2.1.hasDerivAt
      linear_combination hu - (hcramer z hz).2.2
    have heq3 : deriv c1 z * deriv (deriv y1) z + deriv c2 z * deriv (deriv y2) z + deriv c3 z * deriv (deriv y3) z = 0 := by
      have hu := ((((hc1d.hasDerivAt.mul (hy1_d3 z hz).2.2.hasDerivAt).add (hc2d.hasDerivAt.mul (hy2_d3 z hz).2.2.hasDerivAt)).add
        (hc3d.hasDerivAt.mul (hy3_d3 z hz).2.2.hasDerivAt)).congr_of_eventuallyEq
        (eventually_of_mem (hQ_open.mem_nhds hz) fun w hw => (hcramer w hw).2.2.symm)).unique (hSt_d3 z hz).2.2.hasDerivAt
      have hM1 : M_op y1 z = 0 := by rw [show y1 = fun w => I0C w * I0C w from funext fun _ => sq _]; exact M_op_mul_eq_zero hQ_open (by simp [Q]) hI0 hI1 hI0 hI1 (fun w _ => I0C_ode w) (fun w _ => I0C_ode w) hz
      have hM2 : M_op y2 z = 0 := M_op_mul_eq_zero hQ_open (by simp [Q]) hI0 hI1 hK0 hK1 (fun w _ => I0C_ode w) (fun _ hw => K0C_ode hw.1) hz
      have hM3 : M_op y3 z = 0 := by rw [show y3 = fun w => K0C w * K0C w from funext fun _ => sq _]; exact M_op_mul_eq_zero hQ_open (by simp [Q]) hK0 hK1 hK0 hK1 (fun _ hw => K0C_ode hw.1) (fun _ hw => K0C_ode hw.1) hz
      have hMS := M_op_St_eq_zero hz.2
      have hcomb : z ^ 3 * (c1 z * deriv (deriv (deriv y1)) z + c2 z * deriv (deriv (deriv y2)) z +
          c3 z * deriv (deriv (deriv y3)) z - deriv (deriv (deriv St)) z) = 0 := by
        unfold M_op at hM1 hM2 hM3 hMS
        linear_combination c1 z * hM1 + c2 z * hM2 + c3 z * hM3 - hMS -
          3 * z ^ 2 * (hcramer z hz).2.2 - (z - 4 * z ^ 3) * (hcramer z hz).2.1 + 4 * z ^ 2 * (hcramer z hz).1
      have h3eq := sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (pow_ne_zero 3 fun h => by simp [Q, h] at hz))
      linear_combination hu - h3eq
    have hDn := hD_ne z hz
    have hd1_0 : deriv c1 z = 0 := (mul_eq_zero.mp (show D z * deriv c1 z = 0 by
      simp only [D, det3]; linear_combination (deriv y2 z * deriv (deriv y3) z - deriv y3 z * deriv (deriv y2) z) * heq1 +
        (y3 z * deriv (deriv y2) z - y2 z * deriv (deriv y3) z) * heq2 + (y2 z * deriv y3 z - y3 z * deriv y2 z) * heq3)).resolve_left hDn
    have hd2_0 : deriv c2 z = 0 := (mul_eq_zero.mp (show D z * deriv c2 z = 0 by
      simp only [D, det3]; linear_combination (deriv y3 z * deriv (deriv y1) z - deriv y1 z * deriv (deriv y3) z) * heq1 +
        (y1 z * deriv (deriv y3) z - y3 z * deriv (deriv y1) z) * heq2 + (y3 z * deriv y1 z - y1 z * deriv y3 z) * heq3)).resolve_left hDn
    have hd3_0 : deriv c3 z = 0 := (mul_eq_zero.mp (show D z * deriv c3 z = 0 by
      simp only [D, det3]; linear_combination (deriv y1 z * deriv (deriv y2) z - deriv y2 z * deriv (deriv y1) z) * heq1 +
        (y2 z * deriv (deriv y1) z - y1 z * deriv (deriv y2) z) * heq2 + (y1 z * deriv y2 z - y2 z * deriv y1 z) * heq3)).resolve_left hDn
    exact ⟨hd1_0 ▸ hc1d.hasDerivAt, hd2_0 ▸ hc2d.hasDerivAt, hd3_0 ▸ hc3d.hasDerivAt⟩
  let z0 : ℂ := 1 + I
  have hz0 : z0 ∈ Q := by simp [Q, z0]
  refine ⟨c1 z0, c2 z0, c3 z0, fun z hre him => ?_⟩
  rw [← is_const_of_hasDerivAt_zero_of_convex hQ_open hQ_conv (fun w hw => (hc_zero w hw).1) ⟨hre, him⟩ hz0,
    ← is_const_of_hasDerivAt_zero_of_convex hQ_open hQ_conv (fun w hw => (hc_zero w hw).2.1) ⟨hre, him⟩ hz0,
    ← is_const_of_hasDerivAt_zero_of_convex hQ_open hQ_conv (fun w hw => (hc_zero w hw).2.2) ⟨hre, him⟩ hz0]
  exact (hcramer z ⟨hre, him⟩).1.symm

-- ### Section 6: Asymptotics and determination of `(c₁, c₂, c₃) = (0, I * π, 1)`

private noncomputable def besselI0_d1 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

private noncomputable def besselI0_d2 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) / 2) * (x / 2) ^ (2 * k) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

private lemma I0C_d1_ofReal (x : ℝ) : I0C_d1 (x : ℂ) = (besselI0_d1 x : ℂ) := by
  simp only [I0C_d1, besselI0_d1, Complex.ofReal_tsum]; exact tsum_congr fun k => by push_cast; rfl

private lemma I0C_d2_ofReal (x : ℝ) : I0C_d2 (x : ℂ) = (besselI0_d2 x : ℂ) := by
  simp only [I0C_d2, besselI0_d2, Complex.ofReal_tsum]; exact tsum_congr fun k => by push_cast; rfl

private lemma besselI0_ge (x : ℝ) (hx : 0 ≤ x) : 1 + x ^ 2 / 4 ≤ besselI0 x := by
  have hs : Summable (fun k : ℕ => (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) :=
    (summable_I0C_real_bound x).congr fun k => by simp [abs_of_nonneg hx]
  have hle := hs.sum_le_tsum ({0, 1} : Finset ℕ) (fun _ _ => by positivity)
  simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), mul_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, one_pow, div_one, mul_one, Nat.factorial_one] at hle
  unfold besselI0; linarith [show (x / 2) ^ 2 = x ^ 2 / 4 by ring]

private lemma tendsto_besselI0_d1_div_besselI0 :
    Tendsto (fun x : ℝ => besselI0_d1 x / besselI0 x) atTop (𝓝 1) := by
  have hd0 : ∀ x : ℝ, HasDerivAt besselI0 (besselI0_d1 x) x := fun x => by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_I0C (x : ℂ)).comp_ofReal
    simpa [Function.comp_def, I0C_ofReal, I0C_d1_ofReal] using h
  have hd1 : ∀ x : ℝ, HasDerivAt besselI0_d1 (besselI0_d2 x) x := fun x => by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_I0C_d1 (x : ℂ)).comp_ofReal
    simpa [Function.comp_def, I0C_d1_ofReal, I0C_d2_ofReal] using h
  have hode : ∀ x : ℝ, x * besselI0_d2 x + besselI0_d1 x - x * besselI0 x = 0 := fun x => by
    have h := congrArg Complex.re (I0C_ode (x : ℂ))
    rw [deriv_deriv_I0C_eq, deriv_I0C_eq, I0C_d2_ofReal, I0C_d1_ofReal, I0C_ofReal] at h
    simpa [Complex.mul_re] using h
  have hI0_pos : ∀ x ≥ (0 : ℝ), 0 < besselI0 x := fun x hx => by linarith [besselI0_ge x hx, sq_nonneg x]
  have hI1_pos : ∀ x > (0 : ℝ), 0 < besselI0_d1 x := fun x hx => by
    have hs : Summable (fun k : ℕ => (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
        have := I0C_d1_term_le (w := (x : ℂ)) (R := x) hx.le (by simp [abs_of_pos hx]) k
        simpa [abs_of_pos hx, norm_div, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] using this)
        ((summable_I0C_real_bound x).mul_left (x / 2))
    have hle := hs.sum_le_tsum ({0} : Finset ℕ) (fun _ _ => by positivity)
    simp only [Finset.sum_singleton, mul_zero, zero_add, pow_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, mul_one, div_one] at hle
    unfold besselI0_d1; linarith
  have hI1_lt : ∀ x > (0 : ℝ), besselI0_d1 x < besselI0 x := fun x hx => by
    have hmono : MonotoneOn (fun t => besselI0 t ^ 2 - besselI0_d1 t ^ 2) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((continuous_iff_continuousAt.mpr fun t => (hd0 t).continuousAt).pow 2).sub
          ((continuous_iff_continuousAt.mpr fun t => (hd1 t).continuousAt).pow 2)).continuousOn
        (fun t _ => (((hd0 t).pow 2).sub ((hd1 t).pow 2)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht0 : 0 < t := by simpa using ht
          have hd : HasDerivAt (fun s => besselI0 s ^ 2 - besselI0_d1 s ^ 2)
              (2 * besselI0_d1 t ^ 2 / t) t :=
            (((hd0 t).pow 2).sub ((hd1 t).pow 2)).congr_deriv (by
              have h := hode t; field_simp [ht0.ne']; linear_combination -2 * besselI0_d1 t * h)
          rw [hd.deriv]; positivity)
    have h0 : besselI0 0 ^ 2 - besselI0_d1 0 ^ 2 = 1 := by
      have h1 : besselI0 0 = 1 := by have := congrArg Complex.re (I0C_ofReal 0); simp [I0C_zero] at this; linarith
      have h2 : besselI0_d1 0 = 0 := by unfold besselI0_d1; simp [zero_pow (Nat.succ_ne_zero _)]
      rw [h1, h2]; norm_num
    have hge := hmono (le_refl (0 : ℝ)) hx.le hx.le
    dsimp only at hge; rw [h0] at hge
    nlinarith [hI0_pos x hx.le, hI1_pos x hx]
  let r : ℝ → ℝ := fun x => besselI0_d1 x / besselI0 x
  have hr_deriv : ∀ x > (0 : ℝ), HasDerivAt r (1 - r x / x - r x ^ 2) x := fun x hx => by
    refine ((hd1 x).div (hd0 x) (hI0_pos x hx.le).ne').congr_deriv ?_
    have hI := (hI0_pos x hx.le).ne'; have h := hode x
    simp only [r]; field_simp [hx.ne']; linear_combination besselI0 x * h
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨4 / δ, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hr_lt : r x < 1 := (div_lt_one (hI0_pos x hx0.le)).mpr (hI1_lt x hx0)
  have hr_ge : 1 - δ ≤ r x := by
    by_contra hlt; push Not at hlt
    have hslope : ∀ y ∈ Icc (2 / δ) x, r y < 1 - δ → δ / 2 ≤ 1 - r y / y - r y ^ 2 := fun y hy hry => by
      have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
      have h1 : r y / y ≤ δ / 2 := by
        have hlt1 : r y < 1 := (div_lt_one (hI0_pos y hy0.le)).mpr (hI1_lt y hy0)
        have h1y : 2 ≤ δ * y := by have h := hy.1; rwa [div_le_iff₀ hδ, mul_comm] at h
        rw [div_le_iff₀ hy0]; nlinarith
      have h2 : 0 ≤ r y := div_nonneg (hI1_pos y hy0).le (hI0_pos y hy0.le).le
      nlinarith
    have h42 : 4 / δ = 2 / δ + 2 / δ := by ring
    have hX0 : 2 / δ < x := by linarith [show 0 < 2 / δ by positivity]
    have hr_cont : ContinuousOn r (Icc (2 / δ) x) :=
      fun y hy => (hr_deriv y (lt_of_lt_of_le (by positivity) hy.1)).continuousAt.continuousWithinAt
    by_cases hall : ∀ y ∈ Icc (2 / δ) x, r y < 1 - δ
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope r (fun y => 1 - r y / y - r y ^ 2) hX0
        hr_cont (fun y hy => hr_deriv y (lt_trans (by positivity) hy.1))
      have hc_ge := hslope c ⟨hc.1.le, hc.2.le⟩ (hall c ⟨hc.1.le, hc.2.le⟩)
      have hr0 : 0 ≤ r (2 / δ) := div_nonneg (hI1_pos (2 / δ) (by positivity)).le (hI0_pos (2 / δ) (by positivity)).le
      have hdiff : r x - r (2 / δ) = (1 - r c / c - r c ^ 2) * (x - 2 / δ) := by
        rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr hX0.ne')]
      have hge1 : 1 ≤ (δ / 2) * (x - 2 / δ) := by
        have : 2 / δ ≤ x - 2 / δ := by linarith
        calc (1 : ℝ) = (δ / 2) * (2 / δ) := by field_simp [hδ.ne']
          _ ≤ (δ / 2) * (x - 2 / δ) := mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    · push Not at hall
      let S : Set ℝ := Icc (2 / δ) x ∩ r ⁻¹' Ici (1 - δ)
      have hS_ne : S.Nonempty := hall
      have hS_bdd : BddAbove S := ⟨x, fun _ hy => hy.1.2⟩
      have hS_cl : IsClosed S := hr_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let y0 := sSup S
      have hy0_mem : y0 ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
      have hy0_lt : y0 < x := lt_of_le_of_ne hy0_mem.1.2 fun h => by
        have hge : 1 - δ ≤ r x := h ▸ hy0_mem.2; linarith
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope r (fun y => 1 - r y / y - r y ^ 2) hy0_lt
        (hr_cont.mono (Icc_subset_Icc_left hy0_mem.1.1))
        (fun y hy => hr_deriv y (lt_trans (by positivity) (lt_of_le_of_lt hy0_mem.1.1 hy.1)))
      have hc_lt : r c < 1 - δ := by
        by_contra hge; push Not at hge
        have hle : c ≤ y0 := le_csSup hS_bdd ⟨⟨le_trans hy0_mem.1.1 hc.1.le, hc.2.le⟩, hge⟩
        linarith [hc.1]
      have hc_ge := hslope c ⟨le_trans hy0_mem.1.1 hc.1.le, hc.2.le⟩ hc_lt
      have hdiff : r x - r y0 = (1 - r c / c - r c ^ 2) * (x - y0) := by
        rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr hy0_lt.ne')]
      have hy0_ge : 1 - δ ≤ r y0 := hy0_mem.2
      nlinarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left (ε / 2) (1 / 2)], by linarith⟩

private lemma besselK0_ge_const {x u0 : ℝ} (hx : 0 < x) (hu0 : 0 < u0) :
    u0 * Real.exp (-x * Real.cosh u0) ≤ besselK0 x := by
  have hint := integrableOn_exp_neg_mul_cosh hx
  calc u0 * Real.exp (-x * Real.cosh u0)
      = ∫ _ in Ioc (0 : ℝ) u0, Real.exp (-x * Real.cosh u0) := by simp [max_eq_left hu0.le]
    _ ≤ ∫ u in Ioc (0 : ℝ) u0, Real.exp (-x * Real.cosh u) :=
        setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
          fun u hu => Real.exp_le_exp.mpr (by
            have hc : Real.cosh u ≤ Real.cosh u0 := Real.cosh_le_cosh.mpr (by rw [abs_of_pos hu.1, abs_of_pos hu0]; exact hu.2)
            nlinarith)
    _ ≤ besselK0 x := setIntegral_mono_set hint (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)

private lemma tendsto_neg_deriv_K0_div_K0 :
    Tendsto (fun x : ℝ => -(deriv K0C (x : ℂ)).re / besselK0 x) atTop (𝓝 1) := by
  have hK1_eq : ∀ x > (0 : ℝ), -(deriv K0C (x : ℂ)).re =
      ∫ u in Ioi (0 : ℝ), Real.cosh u * Real.exp (-x * Real.cosh u) := fun x hx => by
    rw [deriv_K0C_eq_on (by simpa using hx)]; unfold K0C_d
    have hof := Complex.ofRealCLM.integral_comp_comm (integrableOn_cosh_pow_mul_exp hx 1)
    simp only [Complex.ofRealCLM_apply, pow_one] at hof
    have h1 : (∫ u in Ioi (0 : ℝ), (-1 : ℂ) ^ 1 * (Real.cosh u : ℂ) ^ 1 * Complex.exp (-(x : ℂ) * (Real.cosh u : ℂ))) =
        -((∫ u in Ioi (0 : ℝ), Real.cosh u * Real.exp (-x * Real.cosh u) : ℝ) : ℂ) := by
      rw [← hof, ← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
        simp only [pow_one, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]; ring
    rw [h1]; simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u0, hu0_pos, hu0_cosh⟩ : ∃ u0 > (0 : ℝ), Real.cosh u0 ≤ 1 + ε / 2 := by
    have hcont : ContinuousAt Real.cosh 0 := Real.continuous_cosh.continuousAt
    have hmem : {u : ℝ | Real.cosh u < 1 + ε / 2} ∈ 𝓝 (0 : ℝ) :=
      hcont.preimage_mem_nhds (Iio_mem_nhds (by simpa [Real.cosh_zero] using show (1 : ℝ) < 1 + ε / 2 by linarith))
    rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
    exact ⟨δ / 2, by linarith, (hball (by simp [Metric.mem_ball, abs_of_pos hδ]; linarith)).le⟩
  have hgap : 0 < Real.cosh u0 - Real.cosh (u0 / 2) := by
    have hlt : Real.cosh (u0 / 2) < Real.cosh u0 := Real.cosh_lt_cosh.mpr (by rw [abs_of_pos hu0_pos, abs_of_pos (by linarith)]; linarith)
    linarith
  have htail : Tendsto (fun x : ℝ => (6 / u0) * Real.exp (2 * Real.cosh u0) *
      Real.exp (-x * (Real.cosh u0 - Real.cosh (u0 / 2)))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (r := -(Real.cosh u0 - Real.cosh (u0 / 2)))
      (by linarith) tendsto_id)
    simpa [neg_mul] using (h1.const_mul ((6 / u0) * Real.exp (2 * Real.cosh u0))).congr fun x => by
      simp only [Function.comp_apply, id_eq]; congr 2; ring
  rcases Metric.tendsto_atTop.mp htail (ε / 2) (by linarith) with ⟨X, hX⟩
  refine ⟨max X 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hK0_pos : 0 < besselK0 x := lt_of_lt_of_le (by positivity) (besselK0_ge_const hx0 hu0_pos)
  rw [hK1_eq x hx0]
  have hlo : besselK0 x ≤ ∫ u in Ioi (0 : ℝ), Real.cosh u * Real.exp (-x * Real.cosh u) :=
    setIntegral_mono_on (integrableOn_exp_neg_mul_cosh hx0)
      ((integrableOn_cosh_pow_mul_exp hx0 1).congr (ae_of_all _ fun _ => by simp)) measurableSet_Ioi
      fun u _ => by nlinarith [Real.one_le_cosh u, Real.exp_pos (-x * Real.cosh u)]
  have hint1 : IntegrableOn (fun u => Real.cosh u * Real.exp (-x * Real.cosh u)) (Ioi 0) :=
    (integrableOn_cosh_pow_mul_exp hx0 1).congr (ae_of_all _ fun _ => by simp)
  have hsplit : (∫ u in Ioi (0 : ℝ), Real.cosh u * Real.exp (-x * Real.cosh u)) =
      (∫ u in Ioc (0 : ℝ) u0, Real.cosh u * Real.exp (-x * Real.cosh u)) +
      (∫ u in Ioi u0, Real.cosh u * Real.exp (-x * Real.cosh u)) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint1.mono_set Ioc_subset_Ioi_self) (hint1.mono_set (Set.Ioi_subset_Ioi hu0_pos.le)),
      Ioc_union_Ioi_eq_Ioi hu0_pos.le]
  have hp1 : ∫ u in Ioc (0 : ℝ) u0, Real.cosh u * Real.exp (-x * Real.cosh u) ≤ (1 + ε / 2) * besselK0 x := by
    calc _ ≤ ∫ u in Ioc (0 : ℝ) u0, (1 + ε / 2) * Real.exp (-x * Real.cosh u) :=
          setIntegral_mono_on (hint1.mono_set Ioc_subset_Ioi_self)
            ((integrableOn_exp_neg_mul_cosh hx0).mono_set Ioc_subset_Ioi_self |>.const_mul _) measurableSet_Ioc
            fun u hu => mul_le_mul_of_nonneg_right
              ((Real.cosh_le_cosh.mpr (by rw [abs_of_pos hu.1, abs_of_pos hu0_pos]; exact hu.2)).trans hu0_cosh)
              (Real.exp_pos _).le
      _ = (1 + ε / 2) * ∫ u in Ioc (0 : ℝ) u0, Real.exp (-x * Real.cosh u) := integral_const_mul _ _
      _ ≤ (1 + ε / 2) * besselK0 x := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (integrableOn_exp_neg_mul_cosh hx0) (ae_of_all _ fun _ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall Ioc_subset_Ioi_self)) (by linarith)
  have hp2 : ∫ u in Ioi u0, Real.cosh u * Real.exp (-x * Real.cosh u) ≤
      3 * Real.exp (-(x - 2) * Real.cosh u0) := by
    calc _ ≤ ∫ u in Ioi u0, Real.exp (-(x - 2) * Real.cosh u0) * Real.exp (-1 * Real.cosh u) :=
          setIntegral_mono_on (hint1.mono_set (Set.Ioi_subset_Ioi hu0_pos.le))
            ((integrableOn_exp_neg_mul_cosh zero_lt_one).mono_set (Set.Ioi_subset_Ioi hu0_pos.le) |>.const_mul _)
            measurableSet_Ioi fun u hu => by
              have hc : Real.cosh u ≤ Real.exp (Real.cosh u) := by linarith [Real.add_one_le_exp (Real.cosh u)]
              have h1 : Real.exp (Real.cosh u) * Real.exp (-x * Real.cosh u) =
                  Real.exp (-(x - 2) * Real.cosh u) * Real.exp (-1 * Real.cosh u) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              have h2 : Real.exp (-(x - 2) * Real.cosh u) ≤ Real.exp (-(x - 2) * Real.cosh u0) :=
                Real.exp_le_exp.mpr (by
                  have hcu : Real.cosh u0 ≤ Real.cosh u :=
                    Real.cosh_le_cosh.mpr (by rw [abs_of_pos (lt_trans hu0_pos hu), abs_of_pos hu0_pos]; exact le_of_lt hu)
                  nlinarith)
              calc Real.cosh u * Real.exp (-x * Real.cosh u)
                  ≤ Real.exp (Real.cosh u) * Real.exp (-x * Real.cosh u) := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
                _ = Real.exp (-(x - 2) * Real.cosh u) * Real.exp (-1 * Real.cosh u) := h1
                _ ≤ Real.exp (-(x - 2) * Real.cosh u0) * Real.exp (-1 * Real.cosh u) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-(x - 2) * Real.cosh u0) * ∫ u in Ioi u0, Real.exp (-1 * Real.cosh u) := integral_const_mul _ _
      _ ≤ Real.exp (-(x - 2) * Real.cosh u0) * besselK0 1 := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (integrableOn_exp_neg_mul_cosh zero_lt_one) (ae_of_all _ fun _ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hu0_pos.le))) (Real.exp_pos _).le
      _ ≤ 3 * Real.exp (-(x - 2) * Real.cosh u0) := by
          have hK1 : besselK0 1 ≤ 3 := by simpa using besselK0_le_max_log zero_lt_one
          nlinarith [Real.exp_pos (-(x - 2) * Real.cosh u0)]
  have hratio : 3 * Real.exp (-(x - 2) * Real.cosh u0) / besselK0 x < ε / 2 := by
    have hlow := besselK0_ge_const hx0 (by linarith : 0 < u0 / 2)
    have hlt := hX x (le_trans (le_max_left _ _) hx)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
    calc 3 * Real.exp (-(x - 2) * Real.cosh u0) / besselK0 x
        ≤ 3 * Real.exp (-(x - 2) * Real.cosh u0) / ((u0 / 2) * Real.exp (-x * Real.cosh (u0 / 2))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
      _ = (6 / u0) * Real.exp (2 * Real.cosh u0) * Real.exp (-x * (Real.cosh u0 - Real.cosh (u0 / 2))) := by
          rw [mul_assoc, ← Real.exp_add, div_eq_iff (by positivity)]
          field_simp [hu0_pos.ne']
          rw [show 6 * Real.exp (2 * Real.cosh u0 + -(x * (Real.cosh u0 - Real.cosh (u0 / 2)))) *
              Real.exp (-(x * Real.cosh (u0 / 2))) =
              6 * (Real.exp (2 * Real.cosh u0 + -(x * (Real.cosh u0 - Real.cosh (u0 / 2)))) *
              Real.exp (-(x * Real.cosh (u0 / 2)))) by ring,
            ← Real.exp_add, show 2 * Real.cosh u0 + -(x * (Real.cosh u0 - Real.cosh (u0 / 2))) +
              -(x * Real.cosh (u0 / 2)) = -((x - 2) * Real.cosh u0) by ring]; ring
      _ < ε / 2 := hlt
  have hge1 : 1 ≤ (∫ u in Ioi (0 : ℝ), Real.cosh u * Real.exp (-x * Real.cosh u)) / besselK0 x :=
    (one_le_div hK0_pos).mpr hlo
  have hle_ep : (∫ u in Ioi (0 : ℝ), Real.cosh u * Real.exp (-x * Real.cosh u)) / besselK0 x < 1 + ε := by
    rw [hsplit, add_div]
    have h1 : (∫ u in Ioc (0 : ℝ) u0, Real.cosh u * Real.exp (-x * Real.cosh u)) / besselK0 x ≤ 1 + ε / 2 :=
      (div_le_iff₀ hK0_pos).mpr hp1
    have h2 : (∫ u in Ioi u0, Real.cosh u * Real.exp (-x * Real.cosh u)) / besselK0 x ≤
        3 * Real.exp (-(x - 2) * Real.cosh u0) / besselK0 x := div_le_div_of_nonneg_right hp2 hK0_pos.le
    linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_mul_besselI0_K0 :
    Tendsto (fun x : ℝ => x * besselI0 x * besselK0 x) atTop (𝓝 (1 / 2)) := by
  have hinv : Tendsto (fun x : ℝ => (x * besselI0 x * besselK0 x)⁻¹) atTop (𝓝 2) := by
    have hsum : Tendsto (fun x : ℝ => besselI0_d1 x / besselI0 x + -(deriv K0C (x : ℂ)).re / besselK0 x)
        atTop (𝓝 2) := by
      convert tendsto_besselI0_d1_div_besselI0.add tendsto_neg_deriv_K0_div_K0 using 1; norm_num
    refine hsum.congr' (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun x hx => ?_)
    have hx0 : 0 < x := hx
    have hW := congrArg Complex.re (wronskian_eq (z := (x : ℂ)) (by simpa using hx0))
    rw [deriv_I0C_eq, I0C_d1_ofReal, I0C_ofReal, K0C_ofReal hx0, one_div, ← Complex.ofReal_inv] at hW
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hW
    have hI0 : besselI0 x ≠ 0 := (by linarith [besselI0_ge x hx0.le, sq_nonneg x] : 0 < besselI0 x).ne'
    have hK0 : besselK0 x ≠ 0 := (lt_of_lt_of_le (by positivity) (besselK0_ge_const hx0 zero_lt_one)).ne'
    field_simp [hx0.ne'] at hW ⊢; linarith
  have h := hinv.inv₀ (by norm_num)
  simpa [one_div] using h

private lemma integral_inv_sq_sub_two_I :
    ∫ s in Ioi (0 : ℝ), ((s : ℂ) ^ 2 - 2 * I)⁻¹ = ((π / 4 : ℝ) : ℂ) * (1 + I) := by
  have hat : IntegrableOn (fun s : ℝ => (1 + s ^ 2)⁻¹) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun s _ => by simpa [one_div] using Real.hasDerivAt_arctan s)
      (fun _ _ => by positivity) (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have hint_pos : ∀ c : ℝ, IntegrableOn (fun s : ℝ => c / (s ^ 4 + 4)) (Ioi 0) := fun c =>
    (hat.const_mul |c|).mono' (continuous_const.div (by fun_prop) (fun s => by positivity)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 4 + 4), ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (abs_nonneg c) (by positivity) (by nlinarith [sq_nonneg (s ^ 2 - 1)]))
  have hint_sq : IntegrableOn (fun s : ℝ => s ^ 2 / (s ^ 4 + 4)) (Ioi 0) :=
    (hat.const_mul 2).mono' ((continuous_pow 2).div (by fun_prop) (fun s => by positivity)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ => by
        rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (s ^ 2 - 1)])
  have hsum : ∫ s in Ioi (0 : ℝ), (s ^ 2 + 2) / (s ^ 4 + 4) = π / 2 := by
    let F1 : ℝ → ℝ := fun s => (1 / 2) * (Real.arctan (s - 1) + Real.arctan (s + 1))
    have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F1 ((s ^ 2 + 2) / (s ^ 4 + 4)) s := fun s _ => by
      have h1 : HasDerivAt (fun x => Real.arctan (x - 1)) (1 / (1 + (s - 1) ^ 2)) s := by
        have h := (Real.hasDerivAt_arctan (s - 1)).comp s ((hasDerivAt_id' s).sub_const 1)
        exact h.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => Real.arctan (x + 1)) (1 / (1 + (s + 1) ^ 2)) s := by
        have h := (Real.hasDerivAt_arctan (s + 1)).comp s ((hasDerivAt_id' s).add_const 1)
        exact h.congr_deriv (by ring)
      exact ((h1.add h2).const_mul (1 / 2)).congr_deriv (by
        have : (0 : ℝ) < 1 + (s - 1) ^ 2 := by positivity
        have : (0 : ℝ) < 1 + (s + 1) ^ 2 := by positivity
        have : (0 : ℝ) < s ^ 4 + 4 := by positivity
        field_simp; ring)
    have ht : Tendsto F1 atTop (𝓝 (π / 2)) := by
      have ha : Tendsto (fun s : ℝ => Real.arctan (s - 1)) atTop (𝓝 (π / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          ((tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun s => by dsimp; ring)
      have hb : Tendsto (fun s : ℝ => Real.arctan (s + 1)) atTop (𝓝 (π / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      convert (ha.add hb).const_mul (1 / 2 : ℝ) using 2; ring
    simpa [F1, Real.arctan_neg] using integral_Ioi_of_hasDerivAt_of_tendsto' hd
      ((hint_sq.add (hint_pos 2)).congr (ae_of_all _ fun _ => by simp [add_div])) ht
  have hdiff : ∫ s in Ioi (0 : ℝ), (2 - s ^ 2) / (s ^ 4 + 4) = 0 := by
    let F2 : ℝ → ℝ := fun s => (1 / 4) * Real.log (((s + 1) ^ 2 + 1) / ((s - 1) ^ 2 + 1))
    have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F2 ((2 - s ^ 2) / (s ^ 4 + 4)) s := fun s _ => by
      have hd1 : (0 : ℝ) < (s + 1) ^ 2 + 1 := by positivity
      have hd2 : (0 : ℝ) < (s - 1) ^ 2 + 1 := by positivity
      have hn : HasDerivAt (fun x : ℝ => (x + 1) ^ 2 + 1) (2 * (s + 1)) s := by
        have h := (((hasDerivAt_id' s).add_const 1).mul ((hasDerivAt_id' s).add_const 1)).add_const 1
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply, sq])).congr_deriv (by ring)
      have hdm : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 + 1) (2 * (s - 1)) s := by
        have h := (((hasDerivAt_id' s).sub_const 1).mul ((hasDerivAt_id' s).sub_const 1)).add_const 1
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply, sq])).congr_deriv (by ring)
      exact (((hn.div hdm hd2.ne').log (div_pos hd1 hd2).ne').const_mul (1 / 4 : ℝ)).congr_deriv (by
        have hd4 : (0 : ℝ) < s ^ 4 + 4 := by positivity
        simp only [Pi.div_apply]; field_simp [hd1.ne', hd2.ne', hd4.ne']; ring)
    have ht : Tendsto F2 atTop (𝓝 0) := by
      have hq : Tendsto (fun s : ℝ => ((s + 1) ^ 2 + 1) / ((s - 1) ^ 2 + 1)) atTop (𝓝 1) := by
        have hi1 : Tendsto (fun s : ℝ => 2 / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
        have hi2 : Tendsto (fun s : ℝ => 2 / s ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have h1 : Tendsto (fun s : ℝ => (1 + 2 / s + 2 / s ^ 2) / (1 - 2 / s + 2 / s ^ 2)) atTop (𝓝 1) := by
          have hn := (tendsto_const_nhds (x := (1 : ℝ)).add hi1).add hi2
          have hdm := (tendsto_const_nhds (x := (1 : ℝ)).sub hi1).add hi2
          have hq1 := hn.div hdm (by norm_num)
          simp only [add_zero, sub_zero, div_one] at hq1; exact hq1
        refine h1.congr' (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun s hs => ?_)
        have hs0 : s ≠ 0 := (show 0 < s from hs).ne'
        have hn_eq : 1 + 2 / s + 2 / s ^ 2 = ((s + 1) ^ 2 + 1) / s ^ 2 := by field_simp; ring
        have hd2_eq : 1 - 2 / s + 2 / s ^ 2 = ((s - 1) ^ 2 + 1) / s ^ 2 := by field_simp; ring
        rw [hn_eq, hd2_eq, div_div_div_cancel_right₀ (pow_ne_zero 2 hs0)]
      simpa [F2] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).const_mul (1 / 4 : ℝ)
    simpa [F2] using integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (((hint_pos 2).sub hint_sq).congr (ae_of_all _ fun _ => by simp [sub_div])) ht
  have hI1 : ∫ s in Ioi (0 : ℝ), s ^ 2 / (s ^ 4 + 4) = π / 4 := by
    have h1 := integral_add hint_sq (hint_pos 2); have h2 := integral_sub (hint_pos 2) hint_sq
    simp only [← add_div, ← sub_div] at h1 h2; linarith [hsum, hdiff]
  have hI2 : ∫ s in Ioi (0 : ℝ), 2 / (s ^ 4 + 4) = π / 4 := by
    have h1 := integral_add hint_sq (hint_pos 2); simp only [← add_div] at h1; linarith [hsum, hI1]
  have heq : ∀ s : ℝ, ((s : ℂ) ^ 2 - 2 * I)⁻¹ =
      ((s ^ 2 / (s ^ 4 + 4) : ℝ) : ℂ) + I * ((2 / (s ^ 4 + 4) : ℝ) : ℂ) := fun s => by
    have hd : (s : ℂ) ^ 2 - 2 * I ≠ 0 := fun h => by have := congrArg Complex.im h; simp [sq] at this
    rw [eq_comm, inv_eq_one_div, eq_div_iff hd]; push_cast
    have hd4 : (s : ℂ) ^ 4 + 4 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < s ^ 4 + 4).ne'
    field_simp; ring_nf; simp [Complex.I_sq]; ring
  have hof1 := Complex.ofRealCLM.integral_comp_comm hint_sq
  have hof2 := Complex.ofRealCLM.integral_comp_comm (hint_pos 2)
  simp only [Complex.ofRealCLM_apply] at hof1 hof2
  calc ∫ s in Ioi (0 : ℝ), ((s : ℂ) ^ 2 - 2 * I)⁻¹
      = ∫ s in Ioi (0 : ℝ), (((s ^ 2 / (s ^ 4 + 4) : ℝ) : ℂ) + I * ((2 / (s ^ 4 + 4) : ℝ) : ℂ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ => heq s
    _ = (∫ s in Ioi (0 : ℝ), ((s ^ 2 / (s ^ 4 + 4) : ℝ) : ℂ)) + I * (∫ s in Ioi (0 : ℝ), ((2 / (s ^ 4 + 4) : ℝ) : ℂ)) := by
        have hi1 : IntegrableOn (fun s : ℝ => ((s ^ 2 / (s ^ 4 + 4) : ℝ) : ℂ)) (Ioi 0) :=
          Complex.ofRealCLM.integrable_comp hint_sq
        have hi2 : IntegrableOn (fun s : ℝ => I * ((2 / (s ^ 4 + 4) : ℝ) : ℂ)) (Ioi 0) :=
          (Complex.ofRealCLM.integrable_comp (hint_pos 2)).const_mul I
        rw [integral_add hi1 hi2, integral_const_mul]
    _ = ((π / 4 : ℝ) : ℂ) * (1 + I) := by rw [hof1, hof2, hI1, hI2]; ring

private lemma tendsto_St_div_log_sq :
    Tendsto (fun ε : ℝ => St ((ε : ℂ) * (1 + I)) / ((-Real.log ε : ℝ) : ℂ) ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have hdom : IntegrableOn (fun s : ℝ => (4 + max (-Real.log s) 0) ^ 2 / Real.sqrt (s ^ 4 + 4)) (Ioi 0) := by
    have hlogm : ∀ s : Set ℝ, AEMeasurable (fun x : ℝ => (4 + max (-Real.log x) 0) ^ 2 / Real.sqrt (x ^ 4 + 4))
        (volume.restrict s) := fun _ =>
      ((aemeasurable_const.add (Real.measurable_log.aemeasurable.neg.max aemeasurable_const)).pow_const 2).div
        (by fun_prop : Continuous fun x : ℝ => Real.sqrt (x ^ 4 + 4)).aemeasurable
    have h1 : IntegrableOn (fun s : ℝ => (4 + max (-Real.log s) 0) ^ 2 / Real.sqrt (s ^ 4 + 4)) (Ioc 0 1) := by
      have hpow : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      refine ((integrableOn_const (C := (16 : ℝ)) (by simp)).add (hpow.const_mul 16)).mono' (hlogm _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have hsqrt2 : 2 ≤ Real.sqrt (s ^ 4 + 4) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s ^ 2)])
      have hlog_le : -Real.log s ≤ 4 * s ^ (-(1 / 4 : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs.1 (-(1 / 4 : ℝ)))
        rw [Real.log_rpow hs.1] at this; linarith
      rw [max_eq_left (by linarith [Real.log_nonpos hs.1.le hs.2])]
      have hr2 : (s ^ (-(1 / 4 : ℝ))) ^ 2 = s ^ (-(1 / 2 : ℝ)) := by rw [sq, ← Real.rpow_add hs.1]; norm_num
      have hsq : (4 + -Real.log s) ^ 2 ≤ 32 + 32 * s ^ (-(1 / 2 : ℝ)) := by
        have hle := pow_le_pow_left₀ (by linarith [Real.log_nonpos hs.1.le hs.2]) (by linarith : 4 + -Real.log s ≤ 4 + 4 * s ^ (-(1 / 4 : ℝ))) 2
        nlinarith [hr2, sq_nonneg (s ^ (-(1 / 4 : ℝ)) - 1)]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two hsqrt2).trans (by simp only [Pi.add_apply]; linarith)
    have h2 : IntegrableOn (fun s : ℝ => (4 + max (-Real.log s) 0) ^ 2 / Real.sqrt (s ^ 4 + 4)) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 16).mono'
        (hlogm _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      rw [Real.norm_of_nonneg (by positivity), max_eq_right (by linarith [Real.log_nonneg (le_of_lt hs)]), add_zero]
      have hsqrt : s ^ 2 ≤ Real.sqrt (s ^ 4 + 4) := (Real.sqrt_sq (sq_nonneg s)) ▸ Real.sqrt_le_sqrt (by nlinarith)
      calc (4 : ℝ) ^ 2 / Real.sqrt (s ^ 4 + 4) ≤ 16 / s ^ 2 := by rw [show (4 : ℝ) ^ 2 = 16 by norm_num]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
        _ = 16 * s ^ (-2 : ℝ) := by rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, sq, div_eq_mul_inv]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2
  have hlim_int : Tendsto (fun ε : ℝ => ∫ s in Ioi (0 : ℝ),
      (((besselK0 (ε * s) / (-Real.log ε)) ^ 2 : ℝ) : ℂ) / ((s : ℂ) ^ 2 - 2 * I))
      (𝓝[>] 0) (𝓝 (((π / 4 : ℝ) : ℂ) * (1 + I))) := by
    rw [← integral_inv_sq_sub_two_I]
    refine tendsto_integral_filter_of_dominated_convergence (fun s => (4 + max (-Real.log s) 0) ^ 2 / Real.sqrt (s ^ 4 + 4))
      (eventually_of_mem (Ioo_mem_nhdsGT (Real.exp_pos (-1))) fun ε _ =>
        ((Complex.continuous_ofReal.comp_stronglyMeasurable
          (((stronglyMeasurable_besselK0.comp_measurable (measurable_const.mul measurable_id)).div stronglyMeasurable_const).pow 2)).div
          (by fun_prop : Continuous fun s : ℝ => (s : ℂ) ^ 2 - 2 * I).stronglyMeasurable).aestronglyMeasurable)
      (eventually_of_mem (Ioo_mem_nhdsGT (Real.exp_pos (-1))) fun ε hε =>
        ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
          have hlog_ge : 1 < -Real.log ε := by have := Real.log_lt_log hε.1 hε.2; rw [Real.log_exp] at this; linarith
          have hden : ‖(s : ℂ) ^ 2 - 2 * I‖ = Real.sqrt (s ^ 4 + 4) := by
            rw [Complex.norm_def, Complex.normSq_apply]; simp only [sq, Complex.sub_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im,
              Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, mul_one, zero_add]; congr 1; ring
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hden]
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (besselK0_nonneg _) (by linarith)) ?_ 2) (Real.sqrt_nonneg _)
          have hK := besselK0_le_max_log (mul_pos hε.1 hs)
          have hlm : max (-Real.log (ε * s)) 0 ≤ (-Real.log ε) + max (-Real.log s) 0 := by
            rw [Real.log_mul hε.1.ne' (ne_of_gt hs)]
            exact max_le (by linarith [le_max_left (-Real.log s) 0]) (by linarith [le_max_right (-Real.log s) 0])
          rw [div_le_iff₀ (by linarith)]; nlinarith [le_max_right (-Real.log s) 0])
      hdom (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
        have hrat : Tendsto (fun ε : ℝ => besselK0 (ε * s) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
          have hdiff : Tendsto (fun ε : ℝ => besselK0 (ε * s) / (-Real.log ε) - 1) (𝓝[>] 0) (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
              (by simpa only [mul_zero] using tendsto_inv_neg_log_zero.const_mul (|Real.log s| + 3))
            filter_upwards [Ioo_mem_nhdsGT (lt_min (Real.exp_pos (-1)) (inv_pos.mpr hs))] with ε hε
            have hεs : ε * s < 1 := (mul_lt_mul_of_pos_right (lt_of_lt_of_le hε.2 (min_le_right _ _)) hs).trans_eq (inv_mul_cancel₀ (ne_of_gt hs))
            have hlog_pos : 0 < -Real.log ε := by
              have := Real.log_lt_log hε.1 (lt_of_lt_of_le hε.2 (min_le_left _ _)); rw [Real.log_exp] at this; linarith
            have hK := K0C_sub_neg_log_le (z := ((ε * s : ℝ) : ℂ)) (mul_pos hε.1 hs) hεs rfl
            rw [K0C_ofReal (mul_pos hε.1 hs), ← Complex.ofReal_sub, Complex.norm_real,
              Complex.norm_real, Real.norm_of_nonneg (mul_pos hε.1 hs).le, div_self (mul_pos hε.1 hs).ne', Real.norm_eq_abs] at hK
            rw [Real.norm_eq_abs, show besselK0 (ε * s) / (-Real.log ε) - 1 = (besselK0 (ε * s) - (-Real.log ε)) / (-Real.log ε) by
              have hln0 : Real.log ε ≠ 0 := by linarith
              field_simp [hlog_pos.ne', hln0]; ring, abs_div, abs_of_pos hlog_pos, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hlog_pos.le)
            have htri := abs_sub_le (besselK0 (ε * s)) (-Real.log (ε * s)) (-Real.log ε)
            have hls : |-Real.log (ε * s) - (-Real.log ε)| = |Real.log s| := by rw [Real.log_mul hε.1.ne' (ne_of_gt hs)]; ring_nf; exact abs_neg _
            linarith
          simpa using hdiff.add_const 1
        have hsq : Tendsto (fun ε : ℝ => (besselK0 (ε * s) / (-Real.log ε)) ^ 2) (𝓝[>] 0) (𝓝 1) := by simpa using hrat.pow 2
        simpa [one_div] using (Complex.continuous_ofReal.tendsto 1 |>.comp hsq).div_const ((s : ℂ) ^ 2 - 2 * I))
  have hscaled := hlim_int.const_mul (2 * (1 + I) / ((π : ℂ) * I))
  have hval : (2 * (1 + I) / ((π : ℂ) * I)) * (((π / 4 : ℝ) : ℂ) * (1 + I)) = 1 := by
    push_cast; have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp; ring_nf; simp [Complex.I_sq]
  rw [hval] at hscaled
  refine hscaled.congr' (eventually_of_mem (Ioo_mem_nhdsGT (Real.exp_pos (-1))) fun ε hε => ?_)
  have hlog_ne : ((-Real.log ε : ℝ) : ℂ) ≠ 0 := by
    have := Real.log_lt_log hε.1 hε.2; rw [Real.log_exp] at this; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.1.ne'
  have himg : (fun s : ℝ => ε * s) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext t; exact ⟨fun ⟨_, hs, h⟩ => h ▸ mul_pos hε.1 hs, fun ht => ⟨t / ε, div_pos ht hε.1, mul_div_cancel₀ t hε.1.ne'⟩⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (fun s _ => ((hasDerivAt_id' s).const_mul ε).hasDerivWithinAt) (fun _ _ _ _ h => mul_left_cancel₀ hε.1.ne' h)
    (fun t : ℝ => ((besselK0 t ^ 2 : ℝ) : ℂ) / ((t : ℂ) ^ 2 - ((ε : ℂ) * (1 + I)) ^ 2))
  rw [himg] at hcov; dsimp only; unfold St
  rw [hcov, show (2 * ((ε : ℂ) * (1 + I)) / ((π : ℂ) * I) * ∫ x in Ioi (0 : ℝ), |ε * 1| •
      (((besselK0 (ε * x) ^ 2 : ℝ) : ℂ) / (((ε * x : ℝ) : ℂ) ^ 2 - ((ε : ℂ) * (1 + I)) ^ 2))) /
      ((-Real.log ε : ℝ) : ℂ) ^ 2 =
      (2 * ((ε : ℂ) * (1 + I)) / ((π : ℂ) * I) / ((-Real.log ε : ℝ) : ℂ) ^ 2) *
      ∫ x in Ioi (0 : ℝ), |ε * 1| •
        (((besselK0 (ε * x) ^ 2 : ℝ) : ℂ) / (((ε * x : ℝ) : ℂ) ^ 2 - ((ε : ℂ) * (1 + I)) ^ 2)) by ring,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [Complex.real_smul, mul_one, abs_of_pos hε.1, Complex.ofReal_pow, Complex.ofReal_div]
  have hsq2 : ((ε : ℂ) * (1 + I)) ^ 2 = (ε : ℂ) ^ 2 * (2 * I) := by ring_nf; simp [Complex.I_sq]
  rw [hsq2, show ((ε * s : ℝ) : ℂ) ^ 2 - (ε : ℂ) ^ 2 * (2 * I) = (ε : ℂ) ^ 2 * ((s : ℂ) ^ 2 - 2 * I) by push_cast; ring]
  have hd : ((s : ℂ) ^ 2 - 2 * I) ≠ 0 := fun h => by have := congrArg Complex.im h; simp [sq] at this
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp; rw [Complex.ofReal_pow]

theorem phi_eq_St {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    K0C z * (K0C z + Complex.I * (Real.pi : ℂ) * I0C z) = St z := by
  obtain ⟨c₁, c₂, c₃, hlin⟩ := St_eq_lincomb
  -- Perturbed ray z_r = r + I * exp(-(3/2) * r)
  let δ : ℝ → ℝ := fun r => Real.exp (-(3 / 2 : ℝ) * r)
  let zr : ℝ → ℂ := fun r => (r : ℂ) + I * ((δ r : ℝ) : ℂ)
  have hδ_pos : ∀ r, 0 < δ r := fun r => Real.exp_pos _
  have hzr_re : ∀ r, (zr r).re = r := fun r => by simp [zr]
  have hzr_im : ∀ r, (zr r).im = δ r := fun r => by simp [zr]
  have hI_pert : Tendsto (fun r : ℝ => I0C (zr r) - (besselI0 r : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun r : ℝ => Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (r := -(1 / 2 : ℝ)) (by norm_num) tendsto_id)).const_mul (Real.exp 1)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hδ1 : δ r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmv := (convex_Icc (0 : ℝ) (δ r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ => I0C ((r : ℂ) + I * (y : ℂ)))
      (f' := fun y : ℝ => I * I0C_d1 ((r : ℂ) + I * (y : ℂ))) (C := Real.exp (r + 1))
      (fun y _ => (((hasDerivAt_I0C _).comp y ((hasDerivAt_const y (r : ℂ)).add
        ((hasDerivAt_id' y).ofReal_comp.const_mul I))).congr_deriv (by simp only [Pi.add_apply, Complex.ofReal_one]; ring)).hasDerivWithinAt)
      (fun y hy => by
        rw [norm_mul, Complex.norm_I, one_mul]
        refine (I0C_d1_norm_le _).trans (Real.exp_le_exp.mpr ?_)
        calc ‖(r : ℂ) + I * (y : ℂ)‖ ≤ ‖(r : ℂ)‖ + ‖I * (y : ℂ)‖ := norm_add_le _ _
          _ ≤ r + 1 := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hy.1]; linarith [hy.2])
      (left_mem_Icc.mpr (hδ_pos r).le) (right_mem_Icc.mpr (hδ_pos r).le)
    simp only [Complex.ofReal_zero, mul_zero, add_zero, I0C_ofReal, sub_zero, Real.norm_of_nonneg (hδ_pos r).le] at hmv
    exact hmv.trans_eq (by simp only [δ]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  have hK_pert : ∀ r ≥ (2 : ℝ), ‖K0C (zr r) - (besselK0 r : ℂ)‖ ≤ 8 * Real.exp (-2 * r) := fun r hr => by
    have hmv := (convex_Icc (0 : ℝ) (δ r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ => K0C ((r : ℂ) + I * (y : ℂ)))
      (f' := fun y : ℝ => I * deriv K0C ((r : ℂ) + I * (y : ℂ))) (C := 8 * Real.exp (-r / 2))
      (fun y _ => (((hasDerivAt_K0C (by simp; linarith)).congr_deriv (deriv_K0C_eq_on (by simp; linarith)).symm).comp y
        ((hasDerivAt_const y (r : ℂ)).add ((hasDerivAt_id' y).ofReal_comp.const_mul I))).congr_deriv
        (by simp only [Pi.add_apply, Complex.ofReal_one]; ring) |>.hasDerivWithinAt)
      (fun y _ => by rw [norm_mul, Complex.norm_I, one_mul]; simpa using deriv_K0C_norm_le_exp (z := (r : ℂ) + I * (y : ℂ)) (by simp; linarith))
      (left_mem_Icc.mpr (hδ_pos r).le) (right_mem_Icc.mpr (hδ_pos r).le)
    simp only [Complex.ofReal_zero, mul_zero, add_zero, K0C_ofReal (by linarith : 0 < r), sub_zero,
      Real.norm_of_nonneg (hδ_pos r).le] at hmv
    exact hmv.trans_eq (by simp only [δ]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hIK_lim : Tendsto (fun r : ℝ => zr r * (I0C (zr r) * K0C (zr r))) atTop (𝓝 (1 / 2)) := by
    have hreal : Tendsto (fun r : ℝ => (r : ℂ) * ((besselI0 r : ℂ) * (besselK0 r : ℂ))) atTop (𝓝 (1 / 2)) := by
      have h := Complex.continuous_ofReal.tendsto (1 / 2 : ℝ) |>.comp tendsto_mul_besselI0_K0
      refine (by simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h :
        Tendsto (fun r : ℝ => ((r * besselI0 r * besselK0 r : ℝ) : ℂ)) atTop (𝓝 (1 / 2))).congr
        fun _ => by push_cast; ring
    have hdiff : Tendsto (fun r : ℝ => zr r * (I0C (zr r) * K0C (zr r)) - (r : ℂ) * ((besselI0 r : ℂ) * (besselK0 r : ℂ)))
        atTop (𝓝 0) := by
      have hzr_r : Tendsto (fun r : ℝ => (zr r - (r : ℂ)) * (I0C (zr r) * K0C (zr r))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun r : ℝ => 4 * Real.exp 1 * Real.exp (-(3 / 2 : ℝ) * r)) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (r := -(3 / 2 : ℝ)) (by norm_num) tendsto_id)).const_mul (4 * Real.exp 1)
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        have hK := K0C_norm_le (z := zr r) (by rw [hzr_re]; linarith)
        rw [hzr_re] at hK
        have hK4 : ‖K0C (zr r)‖ ≤ 4 * Real.exp (-r) := by
          have hl : Real.log (1 + 2 / r) ≤ 2 / r := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / r)]
          have h2r : 2 / r ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          have h1r : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          rw [show Real.exp (-r) / r = Real.exp (-r) * (1 / r) by ring] at hK; nlinarith [Real.exp_pos (-r)]
        have hI : ‖I0C (zr r)‖ ≤ Real.exp (r + 1) := (I0C_norm_le _).trans (Real.exp_le_exp.mpr <|
          (norm_add_le (r : ℂ) (I * ((δ r : ℝ) : ℂ))).trans (by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (hδ_pos r).le]
            linarith [Real.exp_le_one_iff.mpr (by linarith : -(3 / 2 : ℝ) * r ≤ 0)]))
        rw [show zr r - (r : ℂ) = I * ((δ r : ℝ) : ℂ) by simp [zr], norm_mul, norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (hδ_pos r).le]
        calc δ r * (‖I0C (zr r)‖ * ‖K0C (zr r)‖) ≤ δ r * (Real.exp (r + 1) * (4 * Real.exp (-r))) := by gcongr
          _ = 4 * Real.exp 1 * Real.exp (-(3 / 2 : ℝ) * r) := by
              simp only [δ]
              have hex : Real.exp (r + 1) * Real.exp (-r) = Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
              linear_combination 4 * Real.exp (-(3 / 2 : ℝ) * r) * hex
      have hrK : Tendsto (fun r : ℝ => (r : ℂ) * (I0C (zr r) * (K0C (zr r) - (besselK0 r : ℂ)))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun r : ℝ => 8 * Real.exp 1 * (r ^ 1 * Real.exp (-r))) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (8 * Real.exp 1)
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
        have hI : ‖I0C (zr r)‖ ≤ Real.exp (r + 1) := (I0C_norm_le _).trans (Real.exp_le_exp.mpr <|
          (norm_add_le (r : ℂ) (I * ((δ r : ℝ) : ℂ))).trans (by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (hδ_pos r).le]
            linarith [Real.exp_le_one_iff.mpr (by linarith : -(3 / 2 : ℝ) * r ≤ 0)]))
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), pow_one]
        calc r * (‖I0C (zr r)‖ * ‖K0C (zr r) - (besselK0 r : ℂ)‖)
            ≤ r * (Real.exp (r + 1) * (8 * Real.exp (-2 * r))) := by gcongr; exact hK_pert r hr
          _ = 8 * Real.exp 1 * (r * Real.exp (-r)) := by
              have hex : Real.exp (r + 1) * Real.exp (-2 * r) = Real.exp 1 * Real.exp (-r) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              linear_combination 8 * r * hex
      have hrI : Tendsto (fun r : ℝ => (r : ℂ) * ((I0C (zr r) - (besselI0 r : ℂ)) * (besselK0 r : ℂ))) atTop (𝓝 0) := by
        have hrt : Tendsto (fun r : ℝ => (r : ℂ) * (besselK0 r : ℂ)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
            (by simpa only [mul_zero] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (4 : ℝ))
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (besselK0_nonneg r), pow_one]
          nlinarith [besselK0_le_exp_of_ge_one hr]
        refine (by simpa using hI_pert.mul hrt : Tendsto (fun r : ℝ => (I0C (zr r) - (besselI0 r : ℂ)) *
          ((r : ℂ) * (besselK0 r : ℂ))) atTop (𝓝 0)).congr fun _ => by ring
      refine (by simpa using (hzr_r.add hrK).add hrI : Tendsto (fun r : ℝ =>
        (zr r - (r : ℂ)) * (I0C (zr r) * K0C (zr r)) + (r : ℂ) * (I0C (zr r) * (K0C (zr r) - (besselK0 r : ℂ))) +
        (r : ℂ) * ((I0C (zr r) - (besselI0 r : ℂ)) * (besselK0 r : ℂ))) atTop (𝓝 0)).congr fun _ => by ring
    simpa using (hreal.add hdiff).congr fun _ => by ring
  have hK2_lim : Tendsto (fun r : ℝ => zr r * K0C (zr r) ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (32 : ℝ))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hK := K0C_norm_le (z := zr r) (by rw [hzr_re]; linarith)
    rw [hzr_re] at hK
    have hK4 : ‖K0C (zr r)‖ ≤ 4 * Real.exp (-r) := by
      have hl : Real.log (1 + 2 / r) ≤ 2 / r := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / r)]
      have h2r : 2 / r ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h1r : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [show Real.exp (-r) / r = Real.exp (-r) * (1 / r) by ring] at hK; nlinarith [Real.exp_pos (-r)]
    have hzn : ‖zr r‖ ≤ 2 * r := (norm_add_le (r : ℂ) (I * ((δ r : ℝ) : ℂ))).trans (by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (hδ_pos r).le]
      linarith [Real.exp_le_one_iff.mpr (by linarith : -(3 / 2 : ℝ) * r ≤ 0)])
    rw [norm_mul, norm_pow, pow_one]
    have hexp2 : Real.exp (-r) ^ 2 ≤ Real.exp (-r) := by
      rw [sq]; exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
    calc ‖zr r‖ * ‖K0C (zr r)‖ ^ 2 ≤ 2 * r * (4 * Real.exp (-r)) ^ 2 := mul_le_mul hzn (pow_le_pow_left₀ (norm_nonneg _) hK4 2) (by positivity) (by positivity)
      _ = 32 * r * Real.exp (-r) ^ 2 := by ring
      _ ≤ 32 * (r * Real.exp (-r)) := by nlinarith [Real.exp_pos (-r)]
  have hSt_lim : Tendsto (fun r : ℝ => zr r * St (zr r)) atTop (𝓝 (I * (π : ℂ) / 2)) := by
    have hdom : IntegrableOn (fun t : ℝ => 16 * besselK0 t ^ 2 + 128 * Real.exp (-(1 / 8 : ℝ) * t)) (Ioi 0) :=
      (integrableOn_besselK0_sq.const_mul 16).add ((integrableOn_exp_mul_Ioi (a := -(1 / 8 : ℝ)) (by norm_num) 0).const_mul 128)
    have hval : ∫ t in Ioi (0 : ℝ), -((besselK0 t ^ 2 : ℝ) : ℂ) = -((π ^ 2 / 4 : ℝ) : ℂ) := by
      rw [integral_neg]; have hof := Complex.ofRealCLM.integral_comp_comm integrableOn_besselK0_sq
      simp only [Complex.ofRealCLM_apply] at hof; rw [hof]
      have hm := integral_besselK0_sq_mul_pow 0
      simp only [mul_zero, pow_zero, mul_one, zero_add, pow_one, cSeq, Nat.factorial_zero, Nat.cast_one, one_pow, div_one] at hm
      rw [hm]
    have hlim_int : Tendsto (fun r : ℝ => ∫ t in Ioi (0 : ℝ),
        ((besselK0 t ^ 2 : ℝ) : ℂ) * (zr r ^ 2 / ((t : ℂ) ^ 2 - zr r ^ 2))) atTop (𝓝 (-((π ^ 2 / 4 : ℝ) : ℂ))) := by
      rw [← hval]
      refine tendsto_integral_filter_of_dominated_convergence (fun t => 16 * besselK0 t ^ 2 + 128 * Real.exp (-(1 / 8 : ℝ) * t))
        (eventually_of_mem (eventually_ge_atTop (4 : ℝ)) fun r _ =>
          ((Complex.continuous_ofReal.comp_stronglyMeasurable (stronglyMeasurable_besselK0.pow 2)).mul
            (continuous_const.div (by fun_prop) (sq_sub_sq_ne_zero (by rw [hzr_im]; exact hδ_pos r))).stronglyMeasurable).aestronglyMeasurable)
        (eventually_of_mem (eventually_ge_atTop (4 : ℝ)) fun r hr =>
          ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
            have hr4 : 4 ≤ r := hr
            have ht0 : 0 < t := ht
            have hδ1 : δ r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hδ2 : δ r ^ 2 ≤ 1 := by nlinarith [hδ_pos r]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_div, norm_pow]
            have hzn2 : ‖zr r‖ ^ 2 ≤ 2 * r ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp only [hzr_re, hzr_im]; nlinarith [hδ_pos r]
            by_cases htr : t ≤ 7 / 8 * r
            · have ht2 : t ^ 2 ≤ (7 / 8 * r) ^ 2 := by nlinarith
              have hre : r ^ 2 / 8 ≤ |((t : ℂ) ^ 2 - zr r ^ 2).re| := by
                have hreq : ((t : ℂ) ^ 2 - zr r ^ 2).re = t ^ 2 - r ^ 2 + δ r ^ 2 := by
                  simp [zr, sq, Complex.mul_re]; ring
                rw [hreq, abs_of_nonpos (by nlinarith)]; nlinarith
              have hden := hre.trans (Complex.abs_re_le_norm _)
              have hrat : ‖zr r‖ ^ 2 / ‖(t : ℂ) ^ 2 - zr r ^ 2‖ ≤ 16 :=
                (div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)).mpr (by nlinarith)
              linarith [mul_le_mul_of_nonneg_left hrat (sq_nonneg (besselK0 t)), Real.exp_pos (-(1 / 8 : ℝ) * t)]
            · push Not at htr
              have him : 2 * r * δ r ≤ |((t : ℂ) ^ 2 - zr r ^ 2).im| := by
                have hieq : ((t : ℂ) ^ 2 - zr r ^ 2).im = -(2 * r * δ r) := by simp [zr, sq, Complex.mul_im]; ring
                rw [hieq, abs_neg, abs_of_pos (by positivity)]
              have hden := him.trans (Complex.abs_im_le_norm _)
              have hrat : ‖zr r‖ ^ 2 / ‖(t : ℂ) ^ 2 - zr r ^ 2‖ ≤ r / δ r := by
                rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (hδ_pos r)]
                nlinarith [hδ_pos r]
              have hK2 : besselK0 t ^ 2 ≤ 16 * Real.exp (-(1 / 8 : ℝ) * t) * Real.exp (-(105 / 64 : ℝ) * r) := by
                have hK := pow_le_pow_left₀ (besselK0_nonneg t) (besselK0_le_exp_of_ge_one (by linarith : 1 ≤ t)) 2
                have hexp : (4 * Real.exp (-t)) ^ 2 = 16 * Real.exp (-(1 / 8 : ℝ) * t) * Real.exp (-(15 / 8 : ℝ) * t) := by
                  rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, sq (Real.exp (-t)), ← Real.exp_add, mul_assoc, ← Real.exp_add]
                  congr 2; ring
                rw [hexp] at hK
                exact hK.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
              have hrexp : r / δ r * Real.exp (-(105 / 64 : ℝ) * r) ≤ 8 := by
                rw [show r / δ r * Real.exp (-(105 / 64 : ℝ) * r) = r * Real.exp (-(9 / 64 : ℝ) * r) by
                  simp only [δ, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]; congr 2; ring]
                have h1 : (9 / 64 : ℝ) * r ≤ Real.exp ((9 / 64 : ℝ) * r) := by linarith [Real.add_one_le_exp ((9 / 64 : ℝ) * r)]
                have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(9 / 64 : ℝ) * r)).le
                rw [← Real.exp_add, show (9 / 64 : ℝ) * r + -(9 / 64 : ℝ) * r = 0 by ring, Real.exp_zero] at h2
                linarith
              have hb : besselK0 t ^ 2 * (‖zr r‖ ^ 2 / ‖(t : ℂ) ^ 2 - zr r ^ 2‖) ≤ 128 * Real.exp (-(1 / 8 : ℝ) * t) := by
                calc _ ≤ 16 * Real.exp (-(1 / 8 : ℝ) * t) * Real.exp (-(105 / 64 : ℝ) * r) * (r / δ r) :=
                      mul_le_mul hK2 hrat (by positivity) (by positivity)
                  _ = 16 * Real.exp (-(1 / 8 : ℝ) * t) * (r / δ r * Real.exp (-(105 / 64 : ℝ) * r)) := by ring
                  _ ≤ 16 * Real.exp (-(1 / 8 : ℝ) * t) * 8 := mul_le_mul_of_nonneg_left hrexp (by positivity)
                  _ = 128 * Real.exp (-(1 / 8 : ℝ) * t) := by ring
              linarith [sq_nonneg (besselK0 t)])
        hdom (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
          have hzt : Tendsto (fun r : ℝ => ‖zr r‖) atTop atTop :=
            tendsto_atTop_mono (fun r => (le_abs_self r).trans (by simpa [hzr_re] using Complex.abs_re_le_norm (zr r))) tendsto_id
          have h0 : Tendsto (fun r : ℝ => ((t : ℂ) / zr r) ^ 2) atTop (𝓝 0) := by
            have h1 : Tendsto (fun r : ℝ => (t : ℂ) / zr r) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_div]; exact tendsto_const_nhds.div_atTop hzt
            simpa using h1.pow 2
          have hrat : Tendsto (fun r : ℝ => zr r ^ 2 / ((t : ℂ) ^ 2 - zr r ^ 2)) atTop (𝓝 (-1)) := by
            have h1 : Tendsto (fun r : ℝ => (1 : ℂ) / (((t : ℂ) / zr r) ^ 2 - 1)) atTop (𝓝 (-1)) := by
              have hq := (tendsto_const_nhds (x := (1 : ℂ))).div (h0.sub_const 1) (by norm_num)
              rw [zero_sub, show (1 : ℂ) / -1 = -1 by norm_num] at hq; exact hq
            refine h1.congr' (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun r hr => ?_)
            have hr0 : 0 < r := hr
            have hzr0 : zr r ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hzr_re] at this; linarith
            rw [div_pow]; field_simp
          simpa only [mul_neg_one] using hrat.const_mul ((besselK0 t ^ 2 : ℝ) : ℂ))
    have hsc := hlim_int.const_mul (2 / ((π : ℂ) * I))
    have ht : (2 / ((π : ℂ) * I)) * (-((π ^ 2 / 4 : ℝ) : ℂ)) = I * (π : ℂ) / 2 := by
      push_cast; have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp; simp [Complex.I_sq]; norm_num
    rw [ht] at hsc
    refine hsc.congr fun r => ?_
    unfold St
    rw [← mul_assoc, show zr r * (2 * zr r / ((π : ℂ) * I)) = 2 / ((π : ℂ) * I) * zr r ^ 2 by ring, mul_assoc]
    congr 1; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  have hI_top : Tendsto (fun r : ℝ => ‖I0C (zr r)‖) atTop atTop := by
    have h1 : Tendsto (fun r : ℝ => 1 + r ^ 2 / 4 - 1) atTop atTop :=
      tendsto_atTop_mono (fun r : ℝ => show r - 1 ≤ 1 + r ^ 2 / 4 - 1 by nlinarith [sq_nonneg (r - 2)])
        ((tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun r => by dsimp; ring)
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ), hI_pert.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with r hr hdist
    have h2 : ‖(besselI0 r : ℂ)‖ ≤ ‖I0C (zr r)‖ + ‖I0C (zr r) - (besselI0 r : ℂ)‖ := by
      have := norm_sub_norm_le (besselI0 r : ℂ) (I0C (zr r))
      rw [norm_sub_rev] at this; linarith
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [besselI0_ge r hr, sq_nonneg r])] at h2
    rw [dist_zero_right] at hdist
    linarith [besselI0_ge r hr]
  have hc1 : c₁ = 0 := by
    have hden_top : Tendsto (fun r : ℝ => ‖zr r * I0C (zr r) ^ 2‖) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hI_top
      filter_upwards [eventually_ge_atTop (1 : ℝ), hI_top.eventually_ge_atTop 1] with r hr hI
      rw [norm_mul, norm_pow]
      have hzn : 1 ≤ ‖zr r‖ := (le_abs_self r).trans (by simpa [hzr_re] using Complex.abs_re_le_norm (zr r)) |> fun h => by linarith
      nlinarith [norm_nonneg (I0C (zr r))]
    have h0 : Tendsto (fun r : ℝ => zr r * St (zr r) / (zr r * I0C (zr r) ^ 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_div]; exact hSt_lim.norm.div_atTop hden_top
    have hc : Tendsto (fun r : ℝ => zr r * St (zr r) / (zr r * I0C (zr r) ^ 2)) atTop (𝓝 c₁) := by
      have h2 : Tendsto (fun r : ℝ => c₂ * (zr r * (I0C (zr r) * K0C (zr r))) / (zr r * I0C (zr r) ^ 2)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_div]; exact (hIK_lim.const_mul c₂).norm.div_atTop hden_top
      have h3 : Tendsto (fun r : ℝ => c₃ * (zr r * K0C (zr r) ^ 2) / (zr r * I0C (zr r) ^ 2)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_div]; exact (hK2_lim.const_mul c₃).norm.div_atTop hden_top
      have hsum : Tendsto (fun r : ℝ => c₁ + c₂ * (zr r * (I0C (zr r) * K0C (zr r))) / (zr r * I0C (zr r) ^ 2) +
          c₃ * (zr r * K0C (zr r) ^ 2) / (zr r * I0C (zr r) ^ 2)) atTop (𝓝 c₁) := by simpa using (tendsto_const_nhds.add h2).add h3
      refine hsum.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hI_top.eventually_ge_atTop 1] with r hr hI
        have hr0 : 0 < r := hr
        have hI_ne : I0C (zr r) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hzr_ne : zr r ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hzr_re] at this; linarith
        rw [hlin (zr r) (by rw [hzr_re]; exact hr0) (by rw [hzr_im]; exact hδ_pos r)]; field_simp)
    exact tendsto_nhds_unique hc h0
  have hc2 : c₂ = I * (π : ℂ) := by
    have hrhs : Tendsto (fun r : ℝ => zr r * St (zr r)) atTop (𝓝 (c₂ * (1 / 2))) := by
      have hcomb : Tendsto (fun r : ℝ => c₂ * (zr r * (I0C (zr r) * K0C (zr r))) + c₃ * (zr r * K0C (zr r) ^ 2))
          atTop (𝓝 (c₂ * (1 / 2))) := by simpa using (hIK_lim.const_mul c₂).add (hK2_lim.const_mul c₃)
      exact hcomb.congr' (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun r hr => by
        dsimp only; rw [hlin (zr r) (by rw [hzr_re]; exact hr) (by rw [hzr_im]; exact hδ_pos r), hc1]; ring)
    linear_combination 2 * tendsto_nhds_unique hrhs hSt_lim
  have hc3 : c₃ = 1 := by
    have hK_div : Tendsto (fun ε : ℝ => K0C ((ε : ℂ) * (1 + I)) / ((-Real.log ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hdiff : Tendsto (fun ε : ℝ => K0C ((ε : ℂ) * (1 + I)) / ((-Real.log ε : ℝ) : ℂ) - 1) (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
          (by simpa only [mul_zero] using tendsto_inv_neg_log_zero.const_mul (‖(1 : ℂ) + I‖ + 2))
        filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
        have hlog_pos : 0 < -Real.log ε := by have := Real.log_lt_log hε.1 hε.2; rw [Real.log_exp] at this; linarith
        have hK := K0C_sub_neg_log_le (z := (ε : ℂ) * (1 + I)) hε.1 (lt_trans hε.2 (by rw [Real.exp_lt_one_iff]; norm_num)) (by simp)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le, mul_div_cancel_left₀ _ hε.1.ne'] at hK
        have hne : ((-Real.log ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
        rw [show K0C ((ε : ℂ) * (1 + I)) / ((-Real.log ε : ℝ) : ℂ) - 1 =
          (K0C ((ε : ℂ) * (1 + I)) - ((-Real.log ε : ℝ) : ℂ)) / ((-Real.log ε : ℝ) : ℂ) by field_simp,
          norm_div, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hK (inv_nonneg.mpr hlog_pos.le)
      simpa using hdiff.add_const 1
    have hI_lim : Tendsto (fun ε : ℝ => I0C ((ε : ℂ) * (1 + I))) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => I0C ((ε : ℂ) * (1 + I))) :=
        differentiable_I0C.continuous.comp (Complex.continuous_ofReal.mul continuous_const)
      convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 1; simp [I0C_zero]
    have hinv_C : Tendsto (fun ε : ℝ => (((-Real.log ε : ℝ) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_inv_neg_log_zero.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε => by
        dsimp only; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [Real.log_neg hε.1 hε.2])])
    have hrhs : Tendsto (fun ε : ℝ => St ((ε : ℂ) * (1 + I)) / ((-Real.log ε : ℝ) : ℂ) ^ 2) (𝓝[>] 0) (𝓝 c₃) := by
      have h1 : Tendsto (fun ε : ℝ => I * (π : ℂ) * I0C ((ε : ℂ) * (1 + I)) *
          (K0C ((ε : ℂ) * (1 + I)) / ((-Real.log ε : ℝ) : ℂ)) * (((-Real.log ε : ℝ) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((hI_lim.const_mul (I * (π : ℂ))).mul hK_div).mul hinv_C)
      have h2 : Tendsto (fun ε : ℝ => c₃ * (K0C ((ε : ℂ) * (1 + I)) / ((-Real.log ε : ℝ) : ℂ)) ^ 2) (𝓝[>] 0) (𝓝 c₃) := by
        simpa using (hK_div.pow 2).const_mul c₃
      have hsum : Tendsto (fun ε : ℝ => I * (π : ℂ) * I0C ((ε : ℂ) * (1 + I)) *
          (K0C ((ε : ℂ) * (1 + I)) / ((-Real.log ε : ℝ) : ℂ)) * (((-Real.log ε : ℝ) : ℂ))⁻¹ +
          c₃ * (K0C ((ε : ℂ) * (1 + I)) / ((-Real.log ε : ℝ) : ℂ)) ^ 2) (𝓝[>] 0) (𝓝 c₃) := by simpa using h1.add h2
      refine hsum.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε => ?_)
      have hne : ((-Real.log ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [Real.log_neg hε.1 hε.2])
      dsimp only; rw [hlin ((ε : ℂ) * (1 + I)) (by simpa using hε.1) (by simpa using hε.1), hc1, hc2]; field_simp; ring
    exact tendsto_nhds_unique hrhs tendsto_St_div_log_sq
  rw [hlin z hre him, hc1, hc2, hc3]; ring

end OMA.A262961Bessel

namespace OMA.A262961Contour

open Real Complex MeasureTheory Filter Topology Finset
open scoped BigOperators
open OMA.S_oeis_a262961

noncomputable def I0C (z : ℂ) : ℂ :=
  ∑' k : ℕ, (z / 2) ^ (2 * k) / ((k.factorial : ℂ) ^ 2)

noncomputable def K0C (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (Real.cosh u : ℂ))

noncomputable def St (z : ℂ) : ℂ :=
  (2 * z / ((Real.pi : ℂ) * Complex.I)) *
    ∫ t in Set.Ioi (0 : ℝ), ((besselK0 t ^ 2 : ℝ) : ℂ) / ((t : ℂ) ^ 2 - z ^ 2)

noncomputable def cSeq (j : ℕ) : ℝ :=
  ((2 * j).factorial : ℝ) ^ 3 / (j.factorial : ℝ) ^ 4

noncomputable def alphaSeq (l : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (4 * (l - 1))) *
    ∑ k ∈ Finset.Icc 1 l, cSeq (l - k) * cSeq (k - 1)

noncomputable def crandallSum (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else ∑ j ∈ Finset.Icc 1 (n - 1), alphaSeq j * alphaSeq (n - j)

private abbrev P0 : Set ℝ := Set.Ioi 0
private lemma mI {a : ℝ} : MeasurableSet (Set.Ioi a) := measurableSet_Ioi
private lemma mC {a b : ℝ} : MeasurableSet (Set.Ioc a b) := measurableSet_Ioc
private noncomputable def aS (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
private def bS (k : ℕ) : ℝ := (k : ℝ) + 2
private lemma aP (k : ℕ) : 0 < aS k := by unfold aS; positivity
private lemma a1 (k : ℕ) : aS k ≤ 1 := by unfold aS; rw [div_le_one (by positivity)]; linarith
private lemma b1 (k : ℕ) : 1 ≤ bS k := by unfold bS; linarith
private lemma ab (k : ℕ) : aS k ≤ bS k := (a1 k).trans (b1 k)
private lemma tb : Tendsto bS atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
private lemma ta : Tendsto aS atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp tb).congr fun _ => by simp [aS, bS, one_div]
private lemma tac : Tendsto (fun k => (aS k : ℂ)) atTop (𝓝 0) := by simpa only [Function.comp_def, ofReal_zero] using continuous_ofReal.continuousAt.tendsto.comp ta

private structure Env where
 ir : ∀ t : ℝ, I0C (t : ℂ) = (besselI0 t : ℂ)
 kr : ∀ {t : ℝ}, 0 < t → K0C (t : ℂ) = (besselK0 t : ℂ)
 id : Differentiable ℂ I0C
 kd : DifferentiableOn ℂ K0C {z : ℂ | 0 < z.re}
 sd : DifferentiableOn ℂ St {z : ℂ | 0 < z.im}
 kl : ∀ {z : ℂ}, 0 < z.re → ‖K0C z‖ ≤ rexp (-z.re) * (1 + Real.log (1 + 2 / z.re)) + rexp (-z.re) / z.re
 il : ∀ z : ℂ, ‖I0C z‖ ≤ rexp ‖z‖
 ph : ∀ {z : ℂ}, 0 < z.re → 0 < z.im → K0C z * (K0C z + I * (π : ℂ) * I0C z) = St z

private lemma aE : ∀ᵐ s ∂volume.restrict P0, s ∈ P0 := ae_restrict_mem mI
private lemma cR : Continuous (ofReal : ℝ → ℂ) := continuous_ofReal
private lemma cEC : Continuous cexp := Complex.continuous_exp
private lemma cED {z : ℂ} : DifferentiableAt ℂ cexp z := Complex.differentiableAt_exp
private lemma cEZ (z : ℂ) : cexp z ≠ 0 := Complex.exp_ne_zero z
private lemma rN {x : ℝ} (h : 0 ≤ x) : ‖x‖ = x := Real.norm_of_nonneg h
private lemma nA (x : ℝ) : ‖x‖ = |x| := Real.norm_eq_abs x
private lemma oN {t : ℝ} (h : 0 < t) : ‖(t : ℂ)‖ = t := by rw [norm_real, nA, abs_of_pos h]
private lemma nP (z : ℂ) : ‖2 * z / ((π : ℂ) * I)‖ = 2 * ‖z‖ / π := by rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, oN pi_pos, norm_I, mul_one]
private lemma q4 {r : ℝ} (h : 0 < r) : (r ^ (-(1 / 4 : ℝ))) ^ 4 = r⁻¹ := by rw [← rpow_natCast, ← rpow_mul h.le]; norm_num; rw [rpow_neg h.le, rpow_one]
private lemma pE (k : ℕ) {t : ℝ} (h : 0 ≤ t) : t ^ k * rexp (-t) ≤ k.factorial :=
 (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp t h k)) (exp_nonneg _)).trans_eq (by rw [mul_right_comm, ← Real.exp_add]; simp)
private lemma nM {f : ℝ → ℂ} {g : ℝ → ℝ} {c : ℝ} (hf : AEStronglyMeasurable f (volume.restrict P0)) (hg : IntegrableOn g P0) (h : ∀ s ∈ P0, ‖f s‖ ≤ c * g s) : ‖∫ s in P0, f s‖ ≤ c * ∫ s in P0, g s :=
 (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on ((hg.const_mul c).mono' hf.norm (by filter_upwards [aE] with s hs; rw [rN (norm_nonneg _)]; exact h s hs)) (hg.const_mul c) mI h).trans_eq (integral_const_mul _ _)
private lemma tI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (hf : IntegrableOn f P0) : Tendsto (fun k => ∫ x in aS k..bS k, f x) atTop (𝓝 (∫ x in P0, f x)) := by
 simp_rw [show ∀ k, ∫ x in aS k..bS k, f x = ∫ x in P0, (Set.Ioc (aS k) (bS k)).indicator f x from fun k => by
  have hs : Set.Ioc (aS k) (bS k) ⊆ P0 := fun _ h => lt_trans (aP k) h.1
  rw [intervalIntegral.integral_of_le (ab k), setIntegral_indicator mC, Set.inter_eq_right.mpr hs]]
 refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun _ => hf.aestronglyMeasurable.indicator mC) hf.norm (fun k => Eventually.of_forall fun x => by by_cases h : x ∈ Set.Ioc (aS k) (bS k) <;> simp [h]) ?_
 filter_upwards [aE] with x hx; refine tendsto_const_nhds.congr' ?_
 filter_upwards [ta.eventually (Iio_mem_nhds hx), tb.eventually (Ici_mem_atTop x)] with k h1 h2; simp [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h1, h2⟩)]
private lemma iR {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : ContinuousOn f P0) {p : ℝ} (hp : -1 < p) (C₀ C₁ : ℝ)
  (h1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖f t‖ ≤ C₀ * t ^ p) (h2 : ∀ t ∈ Set.Ioi (1 : ℝ), ‖f t‖ ≤ C₁ * t ^ (-(2 : ℝ))) : IntegrableOn f P0 := by
 rw [show P0 = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
 exact ⟨(((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp).1).const_mul C₀).mono' ((hf.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable mC) (by filter_upwards [ae_restrict_mem mC] with t ht using h1 t ht),
  ((integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num) zero_lt_one).const_mul C₁).mono' ((hf.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable mI) (by filter_upwards [ae_restrict_mem mI] with t ht using h2 t ht)⟩
private lemma nI {a b M : ℝ} {f : ℝ → ℂ} (h : ∀ v ∈ Set.uIoc a b, ‖f v‖ ≤ M) : ‖I • ∫ v in a..b, f v‖ ≤ M * |b - a| := by
 rw [norm_smul, norm_I, one_mul]; exact intervalIntegral.norm_integral_le_of_norm_le_const h
private noncomputable def ω : ℂ := cexp (-I * (π / 4 : ℂ))
private noncomputable abbrev ry (s : ℝ) : ℂ := (s : ℂ) * ω
private lemma rC : Continuous ry := cR.mul continuous_const
private lemma ωn : ‖ω‖ = 1 := by unfold ω; rw [norm_exp]; simp
private lemma ω2 : ω ^ 2 = -I := by unfold ω; rw [← Complex.exp_nat_mul, show (2 : ℕ) * (-I * (π / 4 : ℂ)) = (-(π / 2) : ℝ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin]; simp
private lemma nry {s : ℝ} (h : 0 < s) : ‖ry s‖ = s := by rw [norm_mul, ωn, mul_one, oN h]
private noncomputable def Sr (z : ℂ) : ℂ := (2 * z / ((π : ℂ) * I)) * ∫ s in P0, K0C (ry s) ^ 2 * ω / (ry s ^ 2 - z ^ 2)
private noncomputable abbrev ce (r v : ℝ) : ℂ := cexp ((Real.log r : ℂ) + (v : ℂ) * I)
private lemma cN {r : ℝ} (h : 0 < r) (v : ℝ) : ‖ce r v‖ = r := by rw [norm_exp]; simp [Real.exp_log h]
private def S4 : Set ℂ := {w : ℂ | 0 < w.re ∧ w.im ≤ 0 ∧ -w.re ≤ w.im}
private def Q1 : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z ≠ 0}
private lemma oQ {t : ℝ} (h : 0 < t) : (t : ℂ) ∈ Q1 := ⟨by simp [h.le], by simp, ofReal_ne_zero.mpr h.ne'⟩
private lemma pQ {z : ℂ} (h1 : 0 < z.re) (h2 : 0 < z.im) : z ∈ Q1 := ⟨h1.le, h2.le, fun h => by rw [h] at h1; simp at h1⟩
private lemma rS {s : ℝ} (h : 0 < s) : ry s ∈ S4 := by
 have h1 : (ry s).re = s * (√2 / 2) := by unfold ry ω; simp [exp_re, cos_pi_div_four]
 have h2 : (ry s).im = -(s * (√2 / 2)) := by unfold ry ω; simp [exp_im, sin_pi_div_four]
 exact ⟨by rw [h1]; positivity, by rw [h2]; nlinarith [sqrt_nonneg 2], by rw [h1, h2]⟩
private lemma e4 {u v : ℝ} (h1 : -(π / 4) ≤ v) (h2 : v ≤ 0) : cexp ((u : ℂ) + (v : ℂ) * I) ∈ S4 := by
 set z := cexp ((u : ℂ) + (v : ℂ) * I); have hr : z.re = rexp u * Real.cos v := (by rw [exp_re]; simp); have hi : z.im = rexp u * Real.sin v := (by rw [exp_im]; simp); have hp := pi_pos
 have hc2 : √2 / 2 ≤ Real.cos v := by simpa [Real.cos_neg, cos_pi_div_four] using strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show -v ≤ π / 4 by linarith)
 have hs2 : -(√2 / 2) ≤ Real.sin v := by simpa [Real.sin_neg, sin_pi_div_four] using strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
 exact ⟨by rw [hr]; have : 0 < √2 / 2 := (by positivity); exact mul_pos (exp_pos u) (by linarith), by rw [hi]; exact mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) (sin_nonpos_of_nonpos_of_neg_pi_le h2 (by linarith)), by rw [hr, hi]; nlinarith [exp_pos u]⟩
private lemma rL {z : ℂ} (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) (s : ℝ) : (‖z‖ ^ 2 + s ^ 2) / 2 ≤ ‖ry s ^ 2 - z ^ 2‖ := by
 set q := z ^ 2; set u := q + I * ((s ^ 2 : ℝ) : ℂ)
 rw [show ry s ^ 2 - q = -u by dsimp [u]; rw [mul_pow, ω2]; push_cast; ring, norm_neg]
 have h1 : u.re = q.re := (by simp [u, -ofReal_pow]); have h2 : u.im = q.im + s ^ 2 := (by simp [u, -ofReal_pow])
 have hq : ((‖z‖ ^ 2 + s ^ 2) / 2) ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [Complex.sq_norm u, normSq_apply, h1, h2]
  have : 0 ≤ q.im := (by dsimp [q]; rw [sq, mul_im]; nlinarith); have hns := Complex.sq_norm q; rw [normSq_apply, norm_pow] at hns; nlinarith [sq_nonneg (‖z‖ ^ 2 - s ^ 2), sq_nonneg s]
 nlinarith [norm_nonneg u, sq_nonneg s, sq_nonneg ‖z‖]
private lemma rN0 {z : ℂ} (hz : z ∈ Q1) (s : ℝ) : ry s ^ 2 - z ^ 2 ≠ 0 := fun h => by have := rL hz.1 hz.2.1 s; have : 0 < ‖z‖ := norm_pos_iff.mpr hz.2.2; rw [h, norm_zero] at *; nlinarith [sq_nonneg s]
private lemma k0c (E : Env) : ContinuousOn (fun s => K0C (ry s)) P0 := E.kd.continuousOn.comp rC.continuousOn fun _ h => (rS h).1
private lemma k0d (E : Env) {w : ℂ} (h : 0 < w.re) : DifferentiableAt ℂ K0C w := E.kd.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds h)
private lemma k0m (E : Env) {z : ℂ} (hz : z ∈ Q1) : AEStronglyMeasurable (fun s => K0C (ry s) ^ 2 * ω / (ry s ^ 2 - z ^ 2)) (volume.restrict P0) := ((((k0c E).pow 2).mul continuousOn_const).div (((rC.pow 2).sub continuous_const).continuousOn) fun s _ => rN0 hz s).aestronglyMeasurable mI
private noncomputable def I1 : ℝ := ∫ u in P0, rexp (-(1 / 16) * u)
private noncomputable def CK : ℝ := 2 * I1 ^ 2
private lemma C0 : 0 ≤ CK := by unfold CK; positivity
private lemma k4 {w : ℂ} (hw : w ∈ S4) : ‖K0C w‖ ^ 2 ≤ CK * rexp (-(‖w‖ / 2)) * ‖w‖ ^ (-(1 / 8 : ℝ)) := by
 have hx := hw.1; set x := w.re; have hwn : 0 < ‖w‖ := hx.trans_le (re_le_norm w)
 have hge : ‖w‖ / 2 ≤ x := by have : ‖w‖ ^ 2 ≤ (2 * x) ^ 2 := (by rw [Complex.sq_norm, normSq_apply]; nlinarith [hw.2.1, hw.2.2]); nlinarith [norm_nonneg w]
 have hK : ‖K0C w‖ ≤ (rexp (-x / 2) * x ^ (-(1 / 16 : ℝ))) * I1 :=
  nM (by fun_prop) (integrableOn_exp_mul_Ioi (a := -(1 / 16 : ℝ)) (by norm_num) 0) fun u _ => by
   rw [norm_exp, show (-w * (Real.cosh u : ℂ)).re = -(x * Real.cosh u) by simp [x]]; set y := x * rexp u
   have hc : 1 / 2 + rexp u / 4 ≤ Real.cosh u := by have := one_le_cosh u; have : rexp u / 2 ≤ Real.cosh u := (by rw [cosh_eq]; linarith [exp_nonneg (-u)]); linarith
   have h16 : x ^ (1 / 16 : ℝ) * rexp ((1 / 16) * u) ≤ rexp (y / 4) := by
    rw [mul_comm (1 / 16 : ℝ), Real.exp_mul, ← mul_rpow hx.le (exp_nonneg u)]
    exact (rpow_le_rpow (by positivity) (by have : 0 < y := (by positivity); linarith [add_one_le_exp (4 * y)] : y ≤ rexp (4 * y)) (by norm_num)).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
   have h2 : rexp (-(y / 4)) ≤ x ^ (-(1 / 16 : ℝ)) * rexp (-(1 / 16) * u) := by rw [neg_mul, Real.exp_neg, rpow_neg hx.le, Real.exp_neg, ← mul_inv]; exact inv_anti₀ (by positivity) h16
   exact ((exp_le_exp.mpr (by dsimp [y]; nlinarith : -(x * Real.cosh u) ≤ -x / 2 + -(y / 4))).trans_eq (Real.exp_add _ _)).trans <| (mul_le_mul_of_nonneg_left h2 (exp_nonneg _)).trans_eq (by ring)
 have hsq : ‖K0C w‖ ^ 2 ≤ I1 ^ 2 * rexp (-x) * x ^ (-(1 / 8 : ℝ)) := by
  have := pow_le_pow_left₀ (norm_nonneg _) hK 2
  rw [mul_pow, mul_pow, show rexp (-x / 2) ^ 2 = rexp (-x) by rw [← Real.exp_nat_mul]; congr 1; ring, show (x ^ (-(1 / 16 : ℝ))) ^ 2 = x ^ (-(1 / 8 : ℝ)) by rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num] at this; linarith
 have hr : x ^ (-(1 / 8 : ℝ)) ≤ 2 * ‖w‖ ^ (-(1 / 8 : ℝ)) := by
  have h2 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
  exact ((rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)).trans_eq (by rw [div_rpow hwn.le zero_le_two, rpow_neg zero_le_two, div_inv_eq_mul, mul_comm])).trans (by have := rpow_nonneg hwn.le (-(1 / 8 : ℝ)); gcongr)
 exact (hsq.trans (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -x ≤ -(‖w‖ / 2) by linarith)) (sq_nonneg _)) hr (rpow_nonneg hx.le _) (by positivity))).trans_eq (by unfold CK; ring)
private lemma ks {w : ℂ} (hw : w ∈ S4) : ‖K0C w‖ ^ 2 ≤ CK * ‖w‖ ^ (-(1 / 8 : ℝ)) :=
 ((k4 hw).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith [norm_nonneg w])) C0) (rpow_nonneg (norm_nonneg w) _))).trans_eq (by ring)
private lemma kl {w : ℂ} (hw : w ∈ S4) (hw1 : 1 ≤ ‖w‖) (k : ℕ) : ‖K0C w‖ ^ 2 * ‖w‖ ^ k ≤ CK * (2 ^ (k + 2) * ((k + 2).factorial : ℝ)) * ‖w‖ ^ (-(2 : ℝ)) := by
 have hwn : 0 < ‖w‖ := by linarith
 have hK := ((k4 hw).trans (mul_le_mul_of_nonneg_left (rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)) (by have := C0; positivity))).trans_eq (mul_one _)
 have hp := mul_le_mul_of_nonneg_left (pE (k + 2) (show 0 ≤ ‖w‖ / 2 by positivity)) (show (0 : ℝ) ≤ 2 ^ (k + 2) by positivity)
 rw [div_pow, show (2 : ℝ) ^ (k + 2) * (‖w‖ ^ (k + 2) / 2 ^ (k + 2) * rexp (-(‖w‖ / 2))) = ‖w‖ ^ (k + 2) * rexp (-(‖w‖ / 2)) by field_simp] at hp
 rw [rpow_neg hwn.le, rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
 exact ((mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ ‖w‖ ^ k * ‖w‖ ^ 2)).trans_eq (by rw [← pow_add]; ring)).trans' (by rw [mul_assoc]) |>.trans (mul_le_mul_of_nonneg_left hp C0)
private lemma k0 {w : ℂ} (hw : w ∈ S4) (hw1 : 1 ≤ ‖w‖) : ‖K0C w‖ ^ 2 ≤ CK * 8 * ‖w‖ ^ (-(2 : ℝ)) := by
 have h := kl hw hw1 0; have h8 : (2 : ℝ) ^ (0 + 2) * ((0 + 2).factorial : ℝ) = 8 := (by norm_num); rwa [pow_zero, mul_one, h8] at h
private lemma ik (E : Env) (k : ℕ) : IntegrableOn (fun s => ‖K0C (ry s)‖ ^ 2 * s ^ k) P0 :=
 iR (((k0c E).norm.pow 2).mul (continuousOn_id.pow k)) (p := -(1 / 8 : ℝ)) (by norm_num) CK (CK * (2 ^ (k + 2) * ((k + 2).factorial : ℝ)))
  (fun s hs => by rw [rN (by have := hs.1; positivity)]; have h := ks (rS hs.1); rw [nry hs.1] at h; nlinarith [sq_nonneg ‖K0C (ry s)‖, pow_le_one₀ (n := k) hs.1.le hs.2])
  (fun s hs => by have h0 := zero_lt_one.trans hs.out; rw [rN (by positivity)]; have h := kl (rS h0) (by rw [nry h0]; exact hs.out.le) k; rwa [nry h0] at h)
private lemma eC {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (g : ℝ → ℂ) (hg : ContinuousOn g (Set.Icc a b)) : (∫ u in Real.log a..Real.log b, (rexp u : ℂ) * g (rexp u)) = ∫ t in a..b, g t := by
 have hcg : ContinuousOn g (rexp '' Set.uIcc (Real.log a) (Real.log b)) := hg.mono fun t ⟨x, hx, hxt⟩ => by
  rw [Set.uIcc_of_le (log_le_log ha hb)] at hx; rw [← hxt]; exact ⟨by simpa [Real.exp_log ha] using exp_le_exp.mpr hx.1, by simpa [Real.exp_log (lt_of_lt_of_le ha hb)] using exp_le_exp.mpr hx.2⟩
 simpa only [Function.comp_apply, real_smul, Real.exp_log ha, Real.exp_log (lt_of_lt_of_le ha hb)] using intervalIntegral.integral_deriv_smul_comp'' (f := rexp) (f' := rexp) (g := g) Real.continuous_exp.continuousOn (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.continuous_exp.continuousOn hcg

private lemma rR {H : ℂ → ℂ} (hd : ∀ w ∈ S4, DifferentiableAt ℂ H w) (C₀ C₁ : ℝ)
  (hsm : ∀ w ∈ S4, ‖w‖ ≤ 1 → ‖H w‖ ≤ C₀ * ‖w‖ ^ (-(1 / 8 : ℝ))) (hlg : ∀ w ∈ S4, 1 ≤ ‖w‖ → ‖H w‖ ≤ C₁ * ‖w‖ ^ (-(2 : ℝ))) : (∫ s in P0, H (ry s) * ω) = ∫ t in P0, H (t : ℂ) := by
 have hcS : ContinuousOn H S4 := fun w hw => (hd w hw).continuousAt.continuousWithinAt
 have hpS : ∀ {t : ℝ}, 0 < t → (t : ℂ) ∈ S4 := fun ht => ⟨by simp [ht], by simp, by simp [ht.le]⟩
 have hip : IntegrableOn (fun t : ℝ => H (t : ℂ)) P0 := iR (hcS.comp cR.continuousOn fun _ h => hpS h) (p := -(1 / 8 : ℝ)) (by norm_num) C₀ C₁
  (fun t ht => by simpa only [oN ht.1] using hsm _ (hpS ht.1) (by rw [oN ht.1]; exact ht.2))
  (fun t ht => by have h0 := zero_lt_one.trans ht.out; simpa only [oN h0] using hlg _ (hpS h0) (by rw [oN h0]; exact ht.out.le))
 have hir : IntegrableOn (fun s : ℝ => H (ry s) * ω) P0 := iR ((hcS.comp rC.continuousOn fun _ h => rS h).mul continuousOn_const) (p := -(1 / 8 : ℝ)) (by norm_num) C₀ C₁
  (fun s hs => by simpa only [norm_mul, ωn, mul_one, nry hs.1] using hsm _ (rS hs.1) (by rw [nry hs.1]; exact hs.2))
  (fun s hs => by have h0 := zero_lt_one.trans hs.out; simpa only [norm_mul, ωn, mul_one, nry h0] using hlg _ (rS h0) (by rw [nry h0]; exact hs.out.le))
 set f : ℂ → ℂ := fun s => H (cexp s) * cexp s; set ed : ℝ → ℂ := fun r => I • ∫ v in (-(π / 4))..(0 : ℝ), H (ce r v) * ce r v
 have hed : ∀ {r M : ℝ}, 0 < r → (∀ v ∈ Set.Ioc (-(π / 4)) 0, ‖H (ce r v)‖ * r ≤ M) → ‖ed r‖ ≤ (π / 4) * M := fun {r M} hr0 hb =>
  (nI (M := M) fun v hv => by rw [Set.uIoc_of_le (by linarith [pi_pos])] at hv; rw [norm_mul, cN hr0 v]; exact hb v hv).trans_eq (by rw [sub_neg_eq_add, zero_add, abs_of_pos (by positivity), mul_comm])
 have hrc : ∀ k, (∫ s in aS k..bS k, H (ry s) * ω) - (∫ t in aS k..bS k, H (t : ℂ)) + ed (bS k) - ed (aS k) = 0 := fun k => by
  set a := aS k; set b := bS k; have ha := aP k; have hab := ab k; set la := Real.log a; set lb := Real.log b
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨la, -(π / 4)⟩ ⟨lb, 0⟩ fun s hs => by
   rw [Set.uIcc_of_le (log_le_log ha hab), Set.uIcc_of_le (by linarith [pi_pos] : -(π / 4) ≤ 0)] at hs
   exact (((hd _ (by rw [← re_add_im s]; exact e4 hs.2.1 hs.2.2)).comp s cED).mul cED).differentiableWithinAt
  change _ = 0 at hc
  rw [show (∫ x in la..lb, f ((x : ℂ) + (-(π / 4) : ℝ) * I)) = ∫ s in a..b, H (ry s) * ω by
    simp_rw [show ∀ x : ℝ, f ((x : ℂ) + (-(π / 4) : ℝ) * I) = (rexp x : ℂ) * (H (ry (rexp x)) * ω) from fun x => by dsimp [f]; rw [show cexp ((x : ℂ) + (-(π / 4) : ℝ) * I) = ry (rexp x) by rw [Complex.exp_add, ← ofReal_exp]; unfold ry ω; congr 2; push_cast; ring]; ring]
    exact eC ha hab _ ((hcS.comp rC.continuousOn fun _ h => rS (lt_of_lt_of_le ha h.1)).mul continuousOn_const),
   show (∫ x in la..lb, f ((x : ℂ) + (0 : ℝ) * I)) = ∫ t in a..b, H (t : ℂ) by
    simp_rw [show ∀ x : ℝ, f ((x : ℂ) + (0 : ℝ) * I) = (rexp x : ℂ) * H (rexp x : ℂ) from fun x => by dsimp [f]; simp only [zero_mul, add_zero, ← ofReal_exp]; ring]
    exact eC ha hab _ (hcS.comp cR.continuousOn fun _ h => hpS (lt_of_lt_of_le ha h.1))] at hc; exact hc
 have hr : Tendsto (fun k => ed (bS k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun k => (π / 4) * (C₁ / bS k)) (fun _ => norm_nonneg _) (fun k => ?_) (by simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp tb).const_mul C₁).const_mul (π / 4))
  have hb : 0 < bS k := (by linarith [b1 k]); refine hed hb fun v hv => ?_
  have hH := hlg _ (e4 hv.1.le hv.2) (by rw [cN hb v]; exact b1 k); rw [cN hb v] at hH
  exact (mul_le_mul_of_nonneg_right hH hb.le).trans_eq (by rw [mul_assoc, rpow_neg hb.le, rpow_two]; field_simp)
 have hl : Tendsto (fun k => ed (aS k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun k => (π / 4) * (C₀ * aS k ^ (7 / 8 : ℝ))) (fun _ => norm_nonneg _) (fun k => ?_) ?_
  · refine hed (aP k) fun v hv => ?_; have hH := hsm _ (e4 hv.1.le hv.2) (by rw [cN (aP k) v]; exact a1 k); rw [cN (aP k) v] at hH
    exact (mul_le_mul_of_nonneg_right hH (aP k).le).trans_eq (by rw [mul_assoc, ← rpow_add_one (aP k).ne']; norm_num)
  · have h1 := (continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 7 / 8)).continuousAt.tendsto.comp ta; rw [zero_rpow (by norm_num)] at h1; simpa using (tendsto_const_nhds.mul h1).const_mul (π / 4)
 have h0 := tendsto_nhds_unique ((((tI hir).sub (tI hip)).add hr).sub hl) (by simpa only [hrc] using tendsto_const_nhds); simp only [add_zero, sub_zero, sub_eq_zero] at h0; exact h0

private lemma sEq (E : Env) {z : ℂ} (hzr : 0 < z.re) (hzi : 0 < z.im) : Sr z = St z := by
 set d := 2 * z.re * z.im; have hd : 0 < d := by positivity
 have hdn : ∀ w ∈ S4, d ≤ ‖w ^ 2 - z ^ 2‖ := fun w hw => by
  have hi : (w ^ 2 - z ^ 2).im = 2 * w.re * w.im - d := by simp [d, sq, mul_im]; ring
  exact (by nlinarith [hw.1, hw.2.1, neg_le_abs (w ^ 2 - z ^ 2).im] : d ≤ |(w ^ 2 - z ^ 2).im|).trans (abs_im_le_norm _)
 have hrt := rR (H := fun w => K0C w ^ 2 / (w ^ 2 - z ^ 2)) (fun w hw => ((k0d E hw.1).pow 2).div ((differentiableAt_id.pow 2).sub (differentiableAt_const _)) fun h => by dsimp at h; have := hdn w hw; rw [h, norm_zero] at this; linarith) (CK / d) (CK * 8 / d)
  (fun w hw _ => by rw [norm_div, norm_pow]; exact (div_le_div₀ (by have := C0; positivity) (ks hw) hd (hdn w hw)).trans_eq (by ring))
  (fun w hw hw1 => by rw [norm_div, norm_pow]; exact (div_le_div₀ (by have := C0; positivity) (k0 hw hw1) hd (hdn w hw)).trans_eq (by ring))
 unfold Sr St; congr 1; simp_rw [mul_div_right_comm]; rw [hrt]
 exact setIntegral_congr_fun mI fun t ht => by rw [E.kr ht]; push_cast; rfl

private lemma rM (E : Env) (j : ℕ) : (∫ s in P0, K0C (ry s) ^ 2 * ry s ^ (2 * j) * ω) = ((∫ t in P0, besselK0 t ^ 2 * t ^ (2 * j) : ℝ) : ℂ) := by
 have hrt := rR (H := fun w => K0C w ^ 2 * w ^ (2 * j)) (fun w hw => ((k0d E hw.1).pow 2).mul (differentiableAt_id.pow (2 * j))) CK (CK * (2 ^ (2 * j + 2) * ((2 * j + 2).factorial : ℝ)))
  (fun w hw hw1 => by rw [norm_mul, norm_pow, norm_pow]; have := ks hw; nlinarith [sq_nonneg ‖K0C w‖, pow_nonneg (norm_nonneg w) (2 * j), pow_le_one₀ (n := 2 * j) (norm_nonneg w) hw1])
  (fun w hw hw1 => by rw [norm_mul, norm_pow, norm_pow]; exact kl hw hw1 (2 * j))
 rw [hrt]; exact (setIntegral_congr_fun mI fun t ht => by rw [E.kr ht]; push_cast; rfl).trans integral_ofReal

private lemma cS (E : Env) : ContinuousOn Sr Q1 := by
 intro z₀ hz₀; have hr₀ : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀.2.2
 have hKi : Integrable (fun s => 8 / ‖z₀‖ ^ 2 * ‖K0C (ry s)‖ ^ 2) (volume.restrict P0) := by simpa only [pow_zero, mul_one] using (ik E 0).const_mul (8 / ‖z₀‖ ^ 2)
 refine ((continuous_const.mul continuous_id).div_const _).continuousWithinAt.mul (continuousWithinAt_of_dominated (bound := fun s => 8 / ‖z₀‖ ^ 2 * ‖K0C (ry s)‖ ^ 2) ?_ ?_ hKi ?_)
 · filter_upwards [self_mem_nhdsWithin] with z hz using k0m E hz
 · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (by positivity : 0 < ‖z₀‖ / 2)), self_mem_nhdsWithin] with z hzb hz
   filter_upwards [aE] with s _
   have hzn : ‖z₀‖ / 2 ≤ ‖z‖ := by linarith [show ‖z - z₀‖ < ‖z₀‖ / 2 by simpa [dist_eq_norm] using hzb, show ‖z₀‖ ≤ ‖z‖ + ‖z - z₀‖ by simpa using norm_sub_le z (z - z₀)]
   rw [norm_div, norm_mul, norm_pow, ωn, mul_one]; exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [rL hz.1 hz.2.1 s, sq_nonneg s] : ‖z₀‖ ^ 2 / 8 ≤ ‖ry s ^ 2 - z ^ 2‖)).trans_eq (by ring)
 · filter_upwards [aE] with s _; exact continuousWithinAt_const.div (continuous_const.sub (continuous_id.pow 2)).continuousWithinAt (rN0 hz₀ s)

private lemma lS (E : Env) {z : ℕ → ℂ} {z₀ y : ℂ} (hz₀ : z₀ ∈ Q1) (hm : ∀ k, z k ∈ Q1) (hl : Tendsto z atTop (𝓝 z₀)) (hy : Tendsto (fun k => Sr (z k)) atTop (𝓝 y)) : Sr z₀ = y :=
 tendsto_nhds_unique ((cS E z₀ hz₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hl (Eventually.of_forall hm))) hy

private lemma sRe (E : Env) {t : ℝ} (ht : 0 < t) : Sr (t : ℂ) = (besselK0 t : ℂ) * ((besselK0 t : ℂ) + I * (π : ℂ) * (besselI0 t : ℂ)) := by
 set z : ℕ → ℂ := fun k => (t : ℂ) + (aS k : ℂ) * I
 have hr : ∀ k, 0 < (z k).re := fun k => by simp [z, ht]
 have hi : ∀ k, 0 < (z k).im := fun k => by simp [z, aP k]
 have hl : Tendsto z atTop (𝓝 (t : ℂ)) := by simpa [z] using tendsto_const_nhds.add (tac.mul tendsto_const_nhds)
 have hK := (k0d E (by simp [ht])).continuousAt.tendsto.comp hl; have hI := E.id.continuous.continuousAt.tendsto.comp hl
 have he := lS E (oQ ht) (fun k => pQ (hr k) (hi k)) hl ((hK.mul (hK.add ((tendsto_const_nhds (x := I * (π : ℂ))).mul hI))).congr fun k => by dsimp only [Function.comp_apply]; rw [E.ph (hr k) (hi k), ← sEq E (hr k) (hi k)])
 rw [E.kr ht, E.ir t] at he; exact he

private lemma sIm (E : Env) {y : ℝ} (hy : 0 < y) : (Sr ((y : ℂ) * I)).im = 0 := by
 set z : ℕ → ℂ := fun k => (aS k : ℂ) + (y : ℂ) * I
 have hr : ∀ k, 0 < (z k).re := fun k => by simp [z, aP k]
 have hi : ∀ k, 0 < (z k).im := fun k => by simp [z, hy]
 have hl : Tendsto z atTop (𝓝 ((y : ℂ) * I)) := by simpa [z] using tac.add tendsto_const_nhds
 rw [lS E ⟨by simp, by simp [hy.le], mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero⟩ (fun k => pQ (hr k) (hi k)) hl (((E.sd.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds (by simp [hy]))).continuousAt.tendsto.comp hl).congr fun k => (sEq E (hr k) (hi k)).symm)]
 unfold St; rw [show 2 * ((y : ℂ) * I) / ((π : ℂ) * I) = ((2 * y / π : ℝ) : ℂ) by push_cast; field_simp [I_ne_zero],
  show (∫ t in P0, ((besselK0 t ^ 2 : ℝ) : ℂ) / ((t : ℂ) ^ 2 - ((y : ℂ) * I) ^ 2)) = ((∫ t in P0, besselK0 t ^ 2 / (t ^ 2 + y ^ 2) : ℝ) : ℂ) from
   (setIntegral_congr_fun mI fun t _ => by rw [show (t : ℂ) ^ 2 - ((y : ℂ) * I) ^ 2 = ((t ^ 2 + y ^ 2 : ℝ) : ℂ) by rw [mul_pow, I_sq]; push_cast; ring]; push_cast; rfl).trans integral_ofReal, ← ofReal_mul, ofReal_im]

private lemma sZ (E : Env) : ∃ C₀ > 0, ∀ z ∈ Q1, ‖Sr z‖ ≤ C₀ * ‖z‖ ^ (-(1 / 4 : ℝ)) := by
 have hd : IntegrableOn (fun s => ‖K0C (ry s)‖ ^ 2 * s ^ (-(3 / 4 : ℝ))) P0 :=
  iR (((k0c E).norm.pow 2).mul (ContinuousOn.rpow_const continuousOn_id fun _ hs => Or.inl (ne_of_gt hs))) (p := -(7 / 8 : ℝ)) (by norm_num) CK (CK * 8)
   (fun s hs => by rw [rN (mul_nonneg (sq_nonneg _) (rpow_nonneg hs.1.le _))]; have h := ks (rS hs.1); rw [nry hs.1] at h; exact (mul_le_mul_of_nonneg_right h (rpow_nonneg hs.1.le _)).trans_eq (by rw [mul_assoc, ← rpow_add hs.1]; norm_num))
   (fun s hs => by have h0 := zero_lt_one.trans hs.out; rw [rN (mul_nonneg (sq_nonneg _) (rpow_nonneg h0.le _))]; have h := k0 (rS h0) (by rw [nry h0]; exact hs.out.le); rw [nry h0] at h; have := rpow_le_one_of_one_le_of_nonpos hs.out.le (by norm_num : -(3 / 4 : ℝ) ≤ 0); nlinarith [sq_nonneg ‖K0C (ry s)‖, rpow_nonneg h0.le (-(3 / 4 : ℝ))])
 set I₀ := ∫ s in P0, ‖K0C (ry s)‖ ^ 2 * s ^ (-(3 / 4 : ℝ)); have hI₀ : 0 ≤ I₀ := setIntegral_nonneg mI fun s hs => mul_nonneg (sq_nonneg _) (rpow_nonneg hs.out.le _)
 refine ⟨4 / π * I₀ + 1, by positivity, fun z hz => ?_⟩; set r := ‖z‖; have hr : 0 < r := norm_pos_iff.mpr hz.2.2
 have hle : ‖∫ s in P0, K0C (ry s) ^ 2 * ω / (ry s ^ 2 - z ^ 2)‖ ≤ 2 * r ^ (-(5 / 4 : ℝ)) * I₀ := nM (k0m E hz) hd fun s hs => by
  have h0 : 0 < s := hs
  have hp : r ^ (5 / 4 : ℝ) * s ^ (3 / 4 : ℝ) ≤ r ^ 2 + s ^ 2 := by
   rw [show r ^ (5 / 4 : ℝ) = (r ^ 2) ^ (5 / 8 : ℝ) by rw [← rpow_two, ← rpow_mul hr.le]; norm_num, show s ^ (3 / 4 : ℝ) = (s ^ 2) ^ (3 / 8 : ℝ) by rw [← rpow_two, ← rpow_mul h0.le]; norm_num]
   exact (by gcongr <;> nlinarith [sq_nonneg r, sq_nonneg s] : _ ≤ (r ^ 2 + s ^ 2) ^ (5 / 8 : ℝ) * (r ^ 2 + s ^ 2) ^ (3 / 8 : ℝ)).trans_eq (by rw [← rpow_add (by positivity)]; norm_num)
  rw [norm_div, norm_mul, norm_pow, ωn, mul_one]; exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ((div_le_div_of_nonneg_right hp zero_le_two).trans (rL hz.1 hz.2.1 s))).trans_eq (by rw [rpow_neg hr.le, rpow_neg h0.le]; field_simp)
 unfold Sr; rw [norm_mul, nP]; have hrm : r * r ^ (-(5 / 4 : ℝ)) = r ^ (-(1 / 4 : ℝ)) := (by rw [mul_comm, ← rpow_add_one hr.ne']; norm_num)
 calc _ ≤ 2 * r / π * (2 * r ^ (-(5 / 4 : ℝ)) * I₀) := by gcongr
  _ = 4 / π * I₀ * r ^ (-(1 / 4 : ℝ)) := by rw [← hrm]; ring
  _ ≤ _ := by have := rpow_nonneg hr.le (-(1 / 4 : ℝ)); gcongr; linarith

private noncomputable def μ (j : ℕ) : ℝ := ∫ t in P0, besselK0 t ^ 2 * t ^ (2 * j)
private noncomputable def aPy (n : ℕ) (z : ℂ) : ℂ := (2 * I / (π : ℂ)) * ∑ j ∈ range n, (μ j : ℂ) / z ^ (2 * j + 1)

private lemma gS {w z : ℂ} (hz : z ≠ 0) (hwz : w ^ 2 - z ^ 2 ≠ 0) (n : ℕ) :
  1 / (w ^ 2 - z ^ 2) = -(∑ j ∈ range n, w ^ (2 * j) / z ^ (2 * j + 2)) + w ^ (2 * n) / (z ^ (2 * n) * (w ^ 2 - z ^ 2)) := by
 induction n with
 | zero => simp
 | succ k ih =>
  rw [sum_range_succ, ih, neg_add, add_assoc]; congr 1; have hzk : z ^ (2 * k) ≠ 0 := pow_ne_zero _ hz
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_add]; field_simp [hz, hwz, hzk]; ring

private lemma sA (E : Env) (n : ℕ) : ∃ Cr > 0, ∀ z ∈ Q1, ‖Sr z - aPy n z‖ ≤ Cr / ‖z‖ ^ (2 * n + 1) := by
 set K : ℝ → ℂ := fun s => K0C (ry s); set In := ∫ s in P0, ‖K s‖ ^ 2 * s ^ (2 * n)
 have hIn : 0 ≤ In := integral_nonneg fun s => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul n) s)
 refine ⟨4 / π * In + 1, by positivity, fun z hz => ?_⟩; have hne := hz.2.2; have hr : 0 < ‖z‖ := norm_pos_iff.mpr hne
 have hKm : ∀ m, ContinuousOn (fun s => K s ^ 2 * ry s ^ m * ω) P0 := fun m => (((k0c E).pow 2).mul (rC.pow m).continuousOn).mul continuousOn_const
 set T : ℕ → ℝ → ℂ := fun j s => K s ^ 2 * ry s ^ (2 * j) * ω / z ^ (2 * j + 2)
 set Rk : ℝ → ℂ := fun s => K s ^ 2 * ry s ^ (2 * n) * ω / (z ^ (2 * n) * (ry s ^ 2 - z ^ 2))
 have hrp : ∀ s ∈ P0, ‖Rk s‖ ≤ 2 / ‖z‖ ^ (2 * n + 2) * (‖K s‖ ^ 2 * s ^ (2 * n)) := fun s hs => by
  simp only [Rk, norm_div, norm_mul, norm_pow, nry hs, ωn, mul_one]
  exact (div_le_div_of_nonneg_left (by have := hs.out; positivity) (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith [rL hz.1 hz.2.1 s, sq_nonneg s] : ‖z‖ ^ 2 / 2 ≤ ‖ry s ^ 2 - z ^ 2‖) (by positivity))).trans_eq (by rw [pow_add]; ring)
 have hit : ∀ j, IntegrableOn (T j) P0 := fun j => ((ik E (2 * j)).const_mul (1 / ‖z‖ ^ (2 * j + 2))).mono' (((hKm (2 * j)).div_const _).aestronglyMeasurable mI)
  (by filter_upwards [aE] with s hs; simp only [T, norm_div, norm_mul, norm_pow, nry hs, ωn, mul_one, one_div_mul_eq_div]; rfl)
 have hRm : AEStronglyMeasurable Rk (volume.restrict P0) := ((hKm (2 * n)).div ((continuous_const.mul ((rC.pow 2).sub continuous_const)).continuousOn) fun s _ => mul_ne_zero (pow_ne_zero _ hne) (rN0 hz s)).aestronglyMeasurable mI
 have hdc : (∫ s in P0, K s ^ 2 * ω / (ry s ^ 2 - z ^ 2)) = -(∑ j ∈ range n, (μ j : ℂ) / z ^ (2 * j + 2)) + ∫ s in P0, Rk s := by
  have hpt : ∀ s ∈ P0, K s ^ 2 * ω / (ry s ^ 2 - z ^ 2) = -(∑ j ∈ range n, T j s) + Rk s := fun s _ => by
   dsimp only [T, Rk]; rw [div_eq_mul_one_div, gS hne (rN0 hz s) n, mul_add, mul_neg, mul_sum]; congr 1; · congr 1; exact sum_congr rfl fun _ _ => by ring
   · ring
  have hsi : IntegrableOn (fun s => -(∑ j ∈ range n, T j s)) P0 := (integrable_finsetSum _ fun j _ => hit j).neg
  have hir : IntegrableOn Rk P0 := ((ik E (2 * n)).const_mul _).mono' hRm (by filter_upwards [aE] with s hs using hrp s hs)
  rw [setIntegral_congr_fun mI hpt, integral_add hsi hir, integral_neg, integral_finsetSum _ fun j _ => hit j]; congr 1; congr 1; exact sum_congr rfl fun j _ => by dsimp only [T]; rw [integral_div, rM E j]; rfl
 have hdf : Sr z - aPy n z = (2 * z / ((π : ℂ) * I)) * ∫ s in P0, Rk s := by
  unfold Sr aPy; rw [hdc, mul_add, mul_neg, mul_sum, mul_sum]
  rw [show -(∑ j ∈ range n, 2 * z / ((π : ℂ) * I) * ((μ j : ℂ) / z ^ (2 * j + 2))) = ∑ j ∈ range n, 2 * I / (π : ℂ) * ((μ j : ℂ) / z ^ (2 * j + 1)) by
   rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ => ?_; rw [pow_succ']; field_simp [ofReal_ne_zero.mpr pi_pos.ne', I_ne_zero, hne, pow_ne_zero (2 * j + 1) hne]; linear_combination -(μ j : ℂ) * I_sq]; ring
 rw [hdf, norm_mul, nP]; have hrl := nM hRm (ik E (2 * n)) hrp
 calc _ ≤ 2 * ‖z‖ / π * (2 / ‖z‖ ^ (2 * n + 2) * In) := by gcongr
  _ = 4 / π * In / ‖z‖ ^ (2 * n + 1) := by rw [pow_succ']; field_simp [hr.ne']; ring
  _ ≤ _ := by gcongr; linarith

private abbrev T4 (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (range n ×ˢ range n) ×ˢ (range n ×ˢ range n)
private abbrev idx (n : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ := (n : ℤ) - 2 - (p.1.1 + p.1.2 + p.2.1 + p.2.2 : ℕ)
private noncomputable abbrev m4 (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ := μ p.1.1 * μ p.1.2 * μ p.2.1 * μ p.2.2
private noncomputable abbrev c4 (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ := cSeq p.1.1 * cSeq p.1.2 * cSeq p.2.1 * cSeq p.2.2
private noncomputable def aC (n : ℕ) : ℝ := (16 / π ^ 4) * ∑ p ∈ T4 n, if idx n p = 0 then m4 p else 0

private lemma iE (m : ℤ) (hm : m ≠ 0) : (I * ∫ v in (0 : ℝ)..(π / 2), cexp (((2 * m : ℤ) : ℂ) * I * (v : ℂ))).im = 0 := by
 set a : ℂ := ((2 * m : ℤ) : ℂ) * I; have ha : a ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) I_ne_zero
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => by simpa [mul_div_cancel_right₀ _ ha] using ((ofRealCLM.hasDerivAt (x := v)).const_mul a).cexp.div_const a) (Continuous.intervalIntegrable (by fun_prop) _ _),
  show I * (cexp (a * ((π / 2 : ℝ) : ℂ)) / a - cexp (a * ((0 : ℝ) : ℂ)) / a) = (((((-1 : ℝ) ^ m - 1) / (2 * (m : ℝ)) : ℝ)) : ℂ) by
   rw [show a * ((π / 2 : ℝ) : ℂ) = (m : ℤ) * ((π : ℂ) * I) by simp only [a]; push_cast; ring, exp_int_mul, exp_pi_mul_I]
   simp only [a, ofReal_zero, mul_zero, Complex.exp_zero]; push_cast; field_simp [I_ne_zero, (Int.cast_ne_zero (α := ℂ)).mpr hm], ofReal_im]

private lemma s4 {α : Type*} [CommRing α] (n : ℕ) (f : ℕ → α) : (∑ j ∈ range n, f j) ^ 4 = ∑ p ∈ T4 n, f p.1.1 * f p.1.2 * f p.2.1 * f p.2.2 := by
 have h2 : (∑ j ∈ range n, f j) ^ 2 = ∑ q ∈ range n ×ˢ range n, f q.1 * f q.2 := by rw [sq, sum_product, sum_mul]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
 rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2, sum_product (s := range n ×ˢ range n), sum_mul]
 refine sum_congr rfl fun _ _ => ?_; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

private lemma eI (n : ℕ) {R : ℝ} (hR : 0 < R) : (I • ∫ v in (0 : ℝ)..(π / 2), ce R v ^ (2 * n) * aPy n (ce R v) ^ 4).im = (π / 2) * aC n := by
 set E : ℤ → ℝ → ℂ := fun m v => cexp (((2 * m : ℤ) : ℂ) * I * (v : ℂ))
 have hex : ∀ v, ce R v ^ (2 * n) * aPy n (ce R v) ^ 4 = ∑ p ∈ T4 n, (((16 / π ^ 4 * m4 p * R ^ (2 * idx n p) : ℝ)) : ℂ) * E (idx n p) v := fun v => by
  set z := ce R v; unfold aPy
  rw [mul_pow, show (2 * I / (π : ℂ)) ^ 4 = ((16 / π ^ 4 : ℝ) : ℂ) by rw [div_pow, mul_pow, show I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num]; push_cast; ring, s4, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ => ?_; set m := idx n ((a, b), (c, d)); set D := z ^ (2 * a + 1) * z ^ (2 * b + 1) * z ^ (2 * c + 1) * z ^ (2 * d + 1)
  have hz1 : z ^ (2 * n) / D = ((R ^ (2 * m) : ℝ) : ℂ) * E m v := by
   dsimp only [D, E]; simp_rw [← pow_add, ← zpow_natCast z]; rw [← zpow_sub₀ (cEZ _),
    show ((2 * n : ℕ) : ℤ) - ((2 * a + 1 + (2 * b + 1) + (2 * c + 1) + (2 * d + 1) : ℕ) : ℤ) = 2 * m by dsimp [m, idx]; omega,
    Complex.exp_add, ← ofReal_exp, Real.exp_log hR, mul_zpow, ← exp_int_mul, ofReal_zpow]; congr 1; congr 1; ring
  rw [← mul_assoc, show ((16 / π ^ 4 * m4 ((a, b), (c, d)) * R ^ (2 * m) : ℝ) : ℂ) * E m v = ((16 / π ^ 4 * (μ a * μ b * μ c * μ d) : ℝ) : ℂ) * (((R ^ (2 * m) : ℝ) : ℂ) * E m v) by push_cast; ring, ← hz1]; dsimp [D]; push_cast; ring
 simp_rw [hex]; rw [intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by dsimp [E]; fun_prop) _ _]
 simp only [smul_eq_mul, mul_sum, im_sum]; unfold aC; rw [← mul_assoc, mul_sum]; refine sum_congr rfl fun p _ => ?_
 set m := idx n p; set c := 16 / π ^ 4 * m4 p * R ^ (2 * m)
 rw [intervalIntegral.integral_const_mul, mul_left_comm, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
 by_cases hm : m = 0
 · simp only [hm, ↓reduceIte]; rw [show ∫ v in (0 : ℝ)..(π / 2), E 0 v = ((π / 2 : ℝ) : ℂ) by simp [E, intervalIntegral.integral_const, real_smul]]; simp [c, hm]; ring
 · simp only [if_neg hm, mul_zero]; rw [iE m hm, mul_zero]

private noncomputable abbrev cr (n : ℕ) (t : ℝ) : ℝ := ((π * besselI0 t) ^ 2 - besselK0 t ^ 2) * besselI0 t * besselK0 t ^ 5 * t ^ (2 * n - 1)

private lemma iS4 (E : Env) (n : ℕ) {t : ℝ} (ht : 0 < t) : ((t : ℂ) ^ (2 * n - 1) * Sr (t : ℂ) ^ 4).im = (-4 * π) * cr n t := by
 rw [sRe E ht]; set K := besselK0 t; set J := besselI0 t; have h3 : I ^ 3 = -I := (by rw [pow_succ, I_sq]; ring); have h4 : I ^ 4 = 1 := (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num)
 set P := (π : ℂ); set K' := (K : ℂ); set J' := (J : ℂ)
 rw [show (K' * (K' + I * P * J')) ^ 4 = ((K ^ 8 - 6 * (π * J) ^ 2 * K ^ 6 + (π * J) ^ 4 * K ^ 4 : ℝ) : ℂ) + (((4 * π * J * K ^ 5 * (K ^ 2 - (π * J) ^ 2) : ℝ)) : ℂ) * I by
  dsimp [P, K', J']; push_cast; linear_combination (6 * P ^ 2 * J' ^ 2 * K' ^ 6) * I_sq + (4 * P ^ 3 * J' ^ 3 * K' ^ 5) * h3 + (P ^ 4 * J' ^ 4 * K' ^ 4) * h4, ← ofReal_pow]
 simp only [mul_im, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one]; ring

private lemma icr (E : Env) {n : ℕ} (hn : 1 ≤ n) : IntegrableOn (cr n) P0 := by
 have hIc : Continuous besselI0 := by rw [show besselI0 = fun t : ℝ => (I0C (t : ℂ)).re by ext t; rw [E.ir t, ofReal_re]]; exact continuous_re.comp (E.id.continuous.comp cR)
 have hKc : ContinuousOn besselK0 P0 := (continuous_re.continuousOn.comp (E.kd.continuousOn.comp cR.continuousOn fun _ h => by simpa using h) (Set.mapsTo_univ _ _)).congr fun t ht => by simp [E.kr ht]
 obtain ⟨C₀, _, hS0⟩ := sZ E; set M := (π ^ 2 + 16) * 4 ^ 5 * ((2 * n + 1).factorial : ℝ)
 refine iR ((((((continuousOn_const.mul hIc.continuousOn).pow 2).sub (hKc.pow 2)).mul hIc.continuousOn).mul (hKc.pow 5)).mul (continuousOn_id.pow _)) (p := (0 : ℝ)) (by norm_num) (C₀ ^ 4 / (4 * π)) M (fun t ht => ?_) (fun t ht => ?_)
 · have h0 := ht.1; have h4p : 0 < 4 * π := (by positivity); have hS := hS0 (t : ℂ) (oQ h0); rw [oN h0] at hS
   have him := congrArg abs (iS4 E n h0); rw [abs_mul, show |-4 * π| = 4 * π by rw [neg_mul, abs_neg, abs_of_pos h4p]] at him
   have htn : t ^ (2 * n - 1) ≤ t := (by simpa using pow_le_pow_of_le_one h0.le ht.2 (show 1 ≤ 2 * n - 1 by omega))
   rw [rpow_zero, mul_one, nA, le_div_iff₀ h4p]
   calc _ = |((t : ℂ) ^ (2 * n - 1) * Sr (t : ℂ) ^ 4).im| := by rw [mul_comm, him]
    _ ≤ t ^ (2 * n - 1) * ‖Sr (t : ℂ)‖ ^ 4 := (abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_pow, norm_pow, oN h0])
    _ ≤ t * (C₀ * t ^ (-(1 / 4 : ℝ))) ^ 4 := by gcongr
    _ = C₀ ^ 4 := by rw [mul_pow, q4 h0]; field_simp [h0.ne']
 · have h0 := zero_lt_one.trans ht.out; set J := besselI0 t; set K := besselK0 t
   have hI : |J| ≤ rexp t := by have h := E.il (t : ℂ); rwa [E.ir t, oN h0, norm_real, nA] at h
   have hK : |K| ≤ 4 * rexp (-t) := by
    have h1 := E.kl (z := (t : ℂ)) (by simpa using h0); rw [E.kr h0, norm_real, nA] at h1; simp only [ofReal_re] at h1
    have := (div_le_iff₀ h0).mpr (by linarith [ht.out] : 2 ≤ 2 * t); have := (log_le_sub_one_of_pos (show 0 < 1 + 2 / t by positivity)).trans (by linarith : 1 + 2 / t - 1 ≤ 2)
    nlinarith [div_le_self (exp_nonneg (-t)) ht.out.le, exp_nonneg (-t)]
   have hK2 : |K| ≤ 4 * rexp t := hK.trans (by gcongr; linarith)
   have hsb : |(π * J) ^ 2 - K ^ 2| ≤ (π ^ 2 + 16) * rexp t ^ 2 := ((abs_sub _ _).trans_eq (by rw [abs_pow, abs_mul, abs_of_pos pi_pos, abs_pow])).trans <| (by gcongr : _ ≤ (π * rexp t) ^ 2 + (4 * rexp t) ^ 2).trans_eq (by ring)
   have hpw := pE (2 * n + 1) h0.le; have he1 : rexp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
   have h1 : rexp t * rexp (-t) = 1 := by rw [← Real.exp_add]; simp
   rw [nA, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos h0, rpow_neg h0.le, rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
   calc _ ≤ ((π ^ 2 + 16) * rexp t ^ 2) * rexp t * (4 * rexp (-t)) ^ 5 * t ^ (2 * n - 1) * t ^ 2 := by gcongr
    _ = (π ^ 2 + 16) * 4 ^ 5 * (t ^ (2 * n + 1) * rexp (-t)) * rexp (-t) := by
       rw [mul_pow, mul_assoc _ (t ^ (2 * n - 1)), show t ^ (2 * n - 1) * t ^ 2 = t ^ (2 * n + 1) by rw [← pow_add]; congr 1; omega,
        show ((π ^ 2 + 16) * rexp t ^ 2) * rexp t * (4 ^ 5 * rexp (-t) ^ 5) * t ^ (2 * n + 1) = (π ^ 2 + 16) * 4 ^ 5 * (t ^ (2 * n + 1) * rexp (-t)) * rexp (-t) * (rexp t * rexp (-t)) ^ 3 by ring, h1]; ring
    _ ≤ M * 1 := by dsimp [M]; gcongr
    _ = M := mul_one _

private lemma e1 {s : ℂ} (h1 : 0 ≤ s.im) (h2 : s.im ≤ π / 2) : cexp s ∈ Q1 :=
 ⟨by rw [exp_re]; exact mul_nonneg (exp_nonneg _) (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩), by rw [exp_im]; exact mul_nonneg (exp_nonneg _) (sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [pi_pos])), cEZ _⟩

private lemma qI (E : Env) {n : ℕ} (hn : 1 ≤ n) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
  (∫ t in r..R, (-4 * π) * cr n t) + (I • ∫ v in (0 : ℝ)..(π / 2), ce R v ^ (2 * n) * Sr (ce R v) ^ 4).im - (I • ∫ v in (0 : ℝ)..(π / 2), ce r v ^ (2 * n) * Sr (ce r v) ^ 4).im = 0 := by
 set g : ℂ → ℂ := fun s => cexp s ^ (2 * n) * Sr (cexp s) ^ 4; set lr := Real.log r; set lR := Real.log R; have hp2 : (0 : ℝ) ≤ π / 2 := (by positivity)
 have hg : ContinuousOn g (Set.uIcc lr lR ×ℂ Set.uIcc 0 (π / 2)) := (cEC.pow (2 * n)).continuousOn.mul (((cS E).comp cEC.continuousOn fun s hs => by rw [Set.uIcc_of_le hp2] at hs; exact e1 hs.2.1 hs.2.2).pow 4)
 have h0 := congrArg Complex.im (integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g ⟨lr, 0⟩ ⟨lR, π / 2⟩ hg fun s hs => by
  have hsi : s.im ∈ Set.Ioo (0 : ℝ) (π / 2) := by simpa [hp2] using hs.2
  have ho : 0 < (cexp s).re ∧ 0 < (cexp s).im := by rw [exp_re, exp_im]; exact ⟨mul_pos (exp_pos _) (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hsi.1], hsi.2⟩), mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi hsi.1 (by linarith [pi_pos, hsi.2]))⟩
  have hd := (E.sd.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds ho.2)).congr_of_eventuallyEq <| by filter_upwards [((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)).mem_nhds ho] with w hw using sEq E hw.1 hw.2
  exact ((cED.pow (2 * n)).mul ((hd.comp s cED).pow 4)).differentiableWithinAt)
 simp only [sub_im, add_im, zero_im] at h0
 have ht : (∫ x in lr..lR, g ((x : ℂ) + (π / 2 : ℝ) * I)).im = 0 := by
  have hp : ∀ x : ℝ, (g ((x : ℂ) + (π / 2 : ℝ) * I)).im = 0 := fun x => by
   dsimp [g]; rw [show cexp ((x : ℂ) + (π / 2 : ℝ) * I) = (rexp x : ℂ) * I by rw [Complex.exp_add, exp_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]; simp,
    show ((rexp x : ℂ) * I) ^ (2 * n) = (((-1 : ℝ) ^ n * rexp x ^ (2 * n) : ℝ) : ℂ) by rw [mul_pow, show I ^ (2 * n) = (-1 : ℂ) ^ n by rw [pow_mul, I_sq]]; push_cast; ring,
    show Sr ((rexp x : ℂ) * I) = ((Sr ((rexp x : ℂ) * I)).re : ℂ) from Complex.ext rfl (by rw [ofReal_im, sIm E (exp_pos x)]), ← ofReal_pow, ← ofReal_mul, ofReal_im]
  have hi : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (π / 2 : ℝ) * I)) volume lr lR := (hg.comp (cR.add continuous_const).continuousOn fun x hx => ⟨by simpa using hx, by simp [Set.right_mem_uIcc]⟩).intervalIntegrable
  rw [← imCLM_apply, ← imCLM.intervalIntegral_comp_comm hi]; simp only [imCLM_apply, hp, intervalIntegral.integral_zero]
 have hb : (∫ x in lr..lR, g ((x : ℂ) + (0 : ℝ) * I)).im = ∫ t in r..R, (-4 * π) * cr n t := by
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (2 * n - 1) * Sr (t : ℂ) ^ 4) (Set.Icc r R) := (cR.pow _).continuousOn.mul (((cS E).comp cR.continuousOn fun _ ht => oQ (lt_of_lt_of_le hr ht.1)).pow 4)
  rw [show (∫ x in lr..lR, g ((x : ℂ) + (0 : ℝ) * I)) = ∫ t in r..R, (t : ℂ) ^ (2 * n - 1) * Sr (t : ℂ) ^ 4 by
   simp_rw [show ∀ x : ℝ, g ((x : ℂ) + (0 : ℝ) * I) = (rexp x : ℂ) * ((rexp x : ℂ) ^ (2 * n - 1) * Sr (rexp x : ℂ) ^ 4) from fun x => by
    dsimp [g]; simp only [zero_mul, add_zero, ← ofReal_exp]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]]
   exact eC hr hrR _ hc, ← imCLM_apply, ← imCLM.intervalIntegral_comp_comm ((Set.uIcc_of_le hrR ▸ hc).intervalIntegrable)]
  exact intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le hrR] at ht; exact iS4 E n (lt_of_lt_of_le hr ht.1)
 change _ = 0 at h0; rw [ht, hb, sub_zero] at h0; exact h0

private lemma p4 {A B : ℂ} {M : ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) : ‖A ^ 4 - B ^ 4‖ ≤ 4 * M ^ 3 * ‖A - B‖ := by
 have hM : 0 ≤ M := (norm_nonneg A).trans hA; have h1 : ‖A + B‖ ≤ 2 * M := (by linarith [norm_add_le A B])
 have h2 : ‖A ^ 2 + B ^ 2‖ ≤ 2 * M ^ 2 := by have := norm_add_le (A ^ 2) (B ^ 2); rw [norm_pow, norm_pow] at this; nlinarith [norm_nonneg A, norm_nonneg B]
 rw [show A ^ 4 - B ^ 4 = (A - B) * (A + B) * (A ^ 2 + B ^ 2) by ring, norm_mul, norm_mul]
 exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma qL (E : Env) {n : ℕ} (hn : 1 ≤ n) : 4 * π * ∫ t in P0, cr n t = (π / 2) * aC n := by
 set ed : ℝ → ℝ := fun r => (I • ∫ v in (0 : ℝ)..(π / 2), ce r v ^ (2 * n) * Sr (ce r v) ^ 4).im
 have nQ : ∀ {f : ℝ → ℂ} {M : ℝ}, (∀ v ∈ Set.Ioc 0 (π / 2), ‖f v‖ ≤ M) → |(I • ∫ v in (0 : ℝ)..(π / 2), f v).im| ≤ (π / 2) * M := fun {f M} hb =>
  (abs_im_le_norm _).trans <| (nI (M := M) fun v hv => by rw [Set.uIoc_of_le (by positivity)] at hv; exact hb v hv).trans_eq (by rw [sub_zero, abs_of_pos (by positivity), mul_comm])
 obtain ⟨C₀, _, hS0⟩ := sZ E
 have hl : Tendsto (fun k => ed (aS k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun k => (π / 2) * (C₀ ^ 4 * aS k)) (fun _ => norm_nonneg _) (fun k => ?_) (by simpa using (tendsto_const_nhds.mul ta).const_mul (π / 2))
  rw [nA]; refine nQ fun v hv => ?_
  have ha := aP k; have hS := hS0 _ (e1 (s := (Real.log (aS k) : ℂ) + (v : ℂ) * I) (by simp [hv.1.le]) (by simp [hv.2])); rw [cN ha v] at hS
  rw [norm_mul, norm_pow, norm_pow, cN ha v]; have hle : aS k ^ (2 * n - 1) ≤ aS k := (by simpa using pow_le_pow_of_le_one ha.le (a1 k) (show 1 ≤ 2 * n - 1 by omega))
  calc _ ≤ aS k ^ (2 * n) * (C₀ * aS k ^ (-(1 / 4 : ℝ))) ^ 4 := by gcongr
   _ = C₀ ^ 4 * aS k ^ (2 * n - 1) := by rw [mul_pow, q4 ha, show aS k ^ (2 * n) = aS k ^ (2 * n - 1) * aS k by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; field_simp [ha.ne']
   _ ≤ _ := by gcongr
 obtain ⟨Cr, hCr, hSa⟩ := sA E n; set CS := (2 / π) * ∑ j ∈ range n, |μ j|
 have hSb : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖aPy n z‖ ≤ CS / ‖z‖ := fun z hz1 => by
  unfold aPy; rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_I, mul_one, oN pi_pos]
  calc _ ≤ 2 / π * ∑ j ∈ range n, |μ j| / ‖z‖ := by
        gcongr; refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_); rw [norm_div, norm_real, nA, norm_pow]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) (by simpa using pow_le_pow_right₀ hz1 (show 1 ≤ 2 * j + 1 by omega))
   _ = _ := by rw [← sum_div]; dsimp [CS]; ring
 have hr : Tendsto (fun k => ed (bS k)) atTop (𝓝 ((π / 2) * aC n)) := by
  suffices h : Tendsto (fun k => ed (bS k) - (π / 2) * aC n) atTop (𝓝 0) by simpa using h.add_const ((π / 2) * aC n)
  rw [tendsto_zero_iff_norm_tendsto_zero]; set Ce := 4 * Cr * (CS + Cr) ^ 3
  refine squeeze_zero (g := fun k => (π / 2) * (Ce / bS k ^ 4)) (fun _ => norm_nonneg _) (fun k => ?_) ?_
  · set b := bS k; have hb : 0 < b := (by linarith [b1 k]); rw [← eI n hb, ← sub_im, nA]
    have hcc : Continuous (ce b) := cEC.comp (continuous_const.add (cR.mul continuous_const))
    have h1 : IntervalIntegrable (fun v => ce b v ^ (2 * n) * Sr (ce b v) ^ 4) volume 0 (π / 2) := ((hcc.pow _).continuousOn.mul (((cS E).comp hcc.continuousOn fun v hv => by rw [Set.uIcc_of_le (by positivity)] at hv; exact e1 (by simp [hv.1]) (by simp [hv.2])).pow 4)).intervalIntegrable
    have h2 : IntervalIntegrable (fun v => ce b v ^ (2 * n) * aPy n (ce b v) ^ 4) volume 0 (π / 2) := ((hcc.pow _).mul ((continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_const.div (hcc.pow _) fun _ => pow_ne_zero _ (cEZ _))).pow 4)).intervalIntegrable _ _
    rw [← smul_sub, ← intervalIntegral.integral_sub h1 h2]; refine nQ fun v hv => ?_
    set z := ce b v; set A := Sr z; set B := aPy n z; have hcn := cN hb v
    have hR := hSa z (e1 (by simp [hv.1.le]) (by simp [hv.2])); have hS := hSb z (by rw [hcn]; exact b1 k); rw [hcn] at hR hS
    have hR1 := hR.trans (div_le_div_of_nonneg_left hCr.le hb (by simpa using pow_le_pow_right₀ (b1 k) (show 1 ≤ 2 * n + 1 by omega)))
    set M := (CS + Cr) / b
    have hA : ‖A‖ ≤ M := (norm_add_le B (A - B)).trans' (by rw [add_sub_cancel]) |>.trans (by dsimp [M]; rw [add_div]; linarith)
    have hB : ‖B‖ ≤ M := by dsimp [M]; rw [add_div]; linarith [show 0 ≤ Cr / b by positivity]
    rw [← mul_sub, norm_mul, norm_pow, hcn]
    calc _ ≤ b ^ (2 * n) * (4 * M ^ 3 * (Cr / b ^ (2 * n + 1))) := by gcongr; exact (p4 hA hB).trans (by gcongr)
     _ = _ := by dsimp [Ce, M]; rw [pow_succ, div_pow]; field_simp [hb.ne']; ring
  · simpa [div_eq_mul_inv, inv_pow] using (((tendsto_inv_atTop_zero.comp tb).pow 4).const_mul Ce).const_mul (π / 2)
 have hbot := tI ((icr E hn).const_mul (-4 * π)); rw [integral_const_mul] at hbot
 have := tendsto_nhds_unique ((hbot.add hr).sub hl) (tendsto_const_nhds.congr fun k => (qI E hn (aP k) (ab k)).symm); linarith

private lemma aEq (hMom : ∀ j : ℕ, ∫ t in P0, besselK0 t ^ 2 * t ^ (2 * j) = π ^ 2 * cSeq j / (4 : ℝ) ^ (3 * j + 1)) {n : ℕ} (hn : 1 ≤ n) :
  (2 / π) ^ 4 * (2 : ℝ) ^ (2 * n - 1) * (1 / 8) * aC n = crandallSum n := by
 have hpi : π ≠ 0 := pi_pos.ne'
 by_cases hn1 : n ≤ 1
 · have h1 : n = 1 := (by omega); subst h1; unfold crandallSum aC; simp only [le_refl, ↓reduceIte, mul_eq_zero]; right; right; apply sum_eq_zero; rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _; exact if_neg (by dsimp [idx]; omega)
 · push Not at hn1; unfold crandallSum; rw [if_neg (by omega)]; set S : ℕ → ℝ := fun l => ∑ k ∈ Icc 1 l, cSeq (l - k) * cSeq (k - 1)
   trans (1 / (2 : ℝ) ^ (4 * (n - 2))) * ∑ p ∈ T4 n, if p.1.1 + p.1.2 + p.2.1 + p.2.2 = n - 2 then c4 p else 0
   · unfold aC; rw [← mul_assoc, mul_sum, mul_sum]; refine sum_congr rfl fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ => ?_
     by_cases h : idx n ((a, b), (c, d)) = 0
     · have h' : a + b + c + d = n - 2 := (by dsimp [idx] at h; omega); rw [if_pos h, if_pos h']; dsimp only [m4]; simp only [μ, hMom]
       have h4p : (4 : ℝ) ^ (3 * a + 1) * 4 ^ (3 * b + 1) * 4 ^ (3 * c + 1) * 4 ^ (3 * d + 1) = 2 ^ (6 * n - 4) := by simp_rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
       have h2p : (2 : ℝ) ^ (2 * n - 1) * 2 ^ (4 * (n - 2)) * 32 = 2 ^ (6 * n - 4) := by simp_rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
       field_simp [hpi]; linear_combination (cSeq a * cSeq b * cSeq c * cSeq d * 8) * (h2p - h4p)
     · rw [if_neg h, if_neg (by dsimp [idx] at h ⊢; omega), mul_zero, mul_zero]
   · trans (1 / (2 : ℝ) ^ (4 * (n - 2))) * ∑ j ∈ Icc 1 (n - 1), S j * S (n - j)
     · congr 1
       have hin : ∀ l, 1 ≤ l → l ≤ n - 1 → S l = ∑ q ∈ range n ×ˢ range n, if q.1 + q.2 = l - 1 then cSeq q.1 * cSeq q.2 else 0 := fun l hl hln => by
        dsimp [S]; rw [sum_product, sum_comm, ← sum_subset (range_mono (show l ≤ n by omega))]
        · trans ∑ b ∈ range l, cSeq (l - 1 - b) * cSeq b
          · exact sum_bij (fun k _ => k - 1) (fun _ h => by simp at h ⊢; omega) (fun _ h1 _ h2 _ => by simp at h1 h2; omega) (fun b hb => ⟨b + 1, by simp at hb ⊢; omega, by omega⟩) (fun _ h => by simp at h; congr 2; omega)
          · refine sum_congr rfl fun b hb => ?_; rw [mem_range] at hb; rw [sum_eq_single (l - 1 - b) (fun _ _ _ => if_neg (by omega)) (fun h => absurd (mem_range.mpr (by omega)) h), if_pos (by omega)]
        · intro b _ hbl; rw [mem_range] at hbl; exact sum_eq_zero fun _ _ => if_neg (by omega)
       symm; trans ∑ j ∈ Icc 1 (n - 1), ∑ p ∈ T4 n, if p.1.1 + p.1.2 = j - 1 ∧ p.2.1 + p.2.2 = n - j - 1 then c4 p else 0
       · refine sum_congr rfl fun j hj => ?_; rw [mem_Icc] at hj
         rw [hin j hj.1 hj.2, hin (n - j) (by omega) (by omega), sum_product (s := range n ×ˢ range n), sum_mul]
         refine sum_congr rfl fun q1 _ => ?_; rw [mul_sum]; refine sum_congr rfl fun q2 _ => ?_
         by_cases h1 : q1.1 + q1.2 = j - 1 <;> by_cases h2 : q2.1 + q2.2 = n - j - 1 <;> simp [h1, h2]; ring
       · rw [sum_comm]; refine sum_congr rfl fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ => ?_; dsimp only
         by_cases hs : a + b + c + d = n - 2
         · rw [if_pos hs, sum_eq_single (a + b + 1) (fun _ _ _ => if_neg (by omega)) (fun h => absurd (mem_Icc.mpr ⟨by omega, by omega⟩) h), if_pos ⟨by omega, by omega⟩]
         · rw [if_neg hs]; exact sum_eq_zero fun _ hj => by rw [mem_Icc] at hj; exact if_neg (by omega)
     · rw [mul_sum]; refine sum_congr rfl fun j hj => ?_; rw [mem_Icc] at hj; unfold alphaSeq
       rw [← show (2 : ℝ) ^ (4 * (j - 1)) * 2 ^ (4 * (n - j - 1)) = 2 ^ (4 * (n - 2)) by rw [← pow_add]; congr 1; omega]; dsimp [S]; ring

theorem crandall_eq_crandallSum
    (hI0_real : ∀ t : ℝ, I0C (t : ℂ) = (besselI0 t : ℂ))
    (hK0_real : ∀ {t : ℝ}, 0 < t → K0C (t : ℂ) = (besselK0 t : ℂ))
    (hI0_diff : Differentiable ℂ I0C)
    (hK0_diff : DifferentiableOn ℂ K0C {z : ℂ | 0 < z.re})
    (hSt_diff : DifferentiableOn ℂ St {z : ℂ | 0 < z.im})
    (hK0_le : ∀ {z : ℂ}, 0 < z.re →
      ‖K0C z‖ ≤ Real.exp (-z.re) * (1 + Real.log (1 + 2 / z.re)) + Real.exp (-z.re) / z.re)
    (hI0_le : ∀ z : ℂ, ‖I0C z‖ ≤ Real.exp ‖z‖)
    (hMom : ∀ j : ℕ, ∫ t in Set.Ioi (0 : ℝ), besselK0 t ^ 2 * t ^ (2 * j) =
      Real.pi ^ 2 * cSeq j / (4 : ℝ) ^ (3 * j + 1))
    (hPhiSt : ∀ {z : ℂ}, 0 < z.re → 0 < z.im →
      K0C z * (K0C z + Complex.I * (Real.pi : ℂ) * I0C z) = St z) :
    ∀ n : ℕ, 1 ≤ n → crandall n = crandallSum n := by
 let E : Env := ⟨hI0_real, @hK0_real, hI0_diff, hK0_diff, hSt_diff, @hK0_le, hI0_le, @hPhiSt⟩
 intro n hn
 have hint : ∫ t in P0, cr n t = (1 / 8) * aC n := mul_left_cancel₀ (show 4 * π ≠ 0 by positivity) (by linarith [qL E hn])
 unfold crandall
 rw [show (∫ t in P0, ((π * besselI0 t) ^ 2 - besselK0 t ^ 2) * besselI0 t * besselK0 t ^ 5 * (2 * t) ^ (2 * n - 1)) =
   (2 : ℝ) ^ (2 * n - 1) * ∫ t in P0, cr n t by rw [← integral_const_mul]; congr 1; ext t; rw [mul_pow]; ring, hint]
 linarith [aEq hMom hn]

end OMA.A262961Contour

theorem OMA.solution : type_of% @OMA.S_oeis_a262961.main := by
  intro n hn
  have heq : OMA.S_oeis_a262961.crandall n = OMA.A262961Alg.crandallSum n :=
    OMA.A262961Contour.crandall_eq_crandallSum
      OMA.A262961Bessel.I0C_ofReal
      OMA.A262961Bessel.K0C_ofReal
      OMA.A262961Bessel.differentiable_I0C
      OMA.A262961Bessel.differentiableOn_K0C
      OMA.A262961Bessel.differentiableOn_St
      OMA.A262961Bessel.K0C_norm_le
      OMA.A262961Bessel.I0C_norm_le
      OMA.A262961Bessel.integral_besselK0_sq_mul_pow
      OMA.A262961Bessel.phi_eq_St
      n hn
  rw [heq]
  exact OMA.A262961Alg.crandallSum_mem_int n
