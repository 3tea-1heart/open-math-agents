import OMAStatements.S_mo_447826_c2
import Mathlib

namespace OMA.P_mo_447826_c2

open scoped BigOperators
open Finset

private lemma succ_mul_choose_eq (n j : ℕ) :
    (n + 1) * n.choose j = (j + 1) * (n + 1).choose (j + 1) := by
  by_cases hle : j ≤ n
  · have hpos : 0 < j.factorial * (n - j).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 := Nat.choose_mul_factorial_mul_factorial hle
    have h2 := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ n + 1 by omega)
    rw [show n + 1 - (j + 1) = n - j by omega, Nat.factorial_succ j] at h2
    calc (n + 1) * n.choose j * (j.factorial * (n - j).factorial)
        = (n + 1) * (n.choose j * j.factorial * (n - j).factorial) := by ring
      _ = (n + 1) * n.factorial := by rw [h1]
      _ = (n + 1).factorial := (Nat.factorial_succ n).symm
      _ = (n + 1).choose (j + 1) * ((j + 1) * j.factorial) * (n - j).factorial := h2.symm
      _ = (j + 1) * (n + 1).choose (j + 1) * (j.factorial * (n - j).factorial) := by ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < j),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1)]

private lemma choose_succ_mul_q (n j : ℕ) :
    ((n + 1 : ℕ) : ℚ) * (n.choose j : ℚ) = ((n + 1 - j : ℕ) : ℚ) * ((n + 1).choose j : ℚ) := by
  have h : (n + 1) * n.choose j = (n + 1 - j) * (n + 1).choose j := by
    by_cases hle : j ≤ n + 1
    · cases j with
      | zero => simp
      | succ j =>
        have h4 : (n + 1) * n.choose (j + 1) + (n + 1) * n.choose j = (n + 1) * (n + 1).choose (j + 1) := by
          rw [← mul_add, Nat.add_comm (n.choose (j + 1)), ← Nat.choose_succ_succ]
        have h5 : (n + 1) * n.choose j = (j + 1) * (n + 1).choose (j + 1) :=
          succ_mul_choose_eq n j
        have h6 : (n + 1 - (j + 1)) * (n + 1).choose (j + 1) + (j + 1) * (n + 1).choose (j + 1) =
            (n + 1) * (n + 1).choose (j + 1) := by
          rw [← add_mul, Nat.sub_add_cancel hle]
        omega
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < j),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j)]
  exact_mod_cast h

private lemma choose_pred_mul_q (n j : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) * ((n - 1).choose j : ℚ) = ((n - j : ℕ) : ℚ) * (n.choose j : ℚ) := by
  have := choose_succ_mul_q (n - 1) j
  rw [Nat.sub_add_cancel hn] at this
  exact this

private lemma choose_succ_right_q (m j : ℕ) :
    ((j : ℚ) + 1) * (m.choose (j + 1) : ℚ) = ((m - j : ℕ) : ℚ) * (m.choose j : ℚ) := by
  have h : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) := Nat.choose_succ_right_eq m j
  have h' : (j + 1) * m.choose (j + 1) = (m - j) * m.choose j := by linarith
  exact_mod_cast h'

private def clausenB (u : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (m + 1), (m.choose j : ℚ) * u j

private lemma clausen_B_rec (u : ℕ → ℚ) (c : ℚ)
    (hu : ∀ j : ℕ, ((j : ℚ) + 1) ^ 2 * u (j + 1) = -((j : ℚ) ^ 2 + (j : ℚ) + c) * u j)
    (n : ℕ) :
    -((n : ℚ) + 1) ^ 2 * clausenB u (n + 1) + (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + (1 - c)) * clausenB u n
      - (n : ℚ) ^ 2 * (if n = 0 then 0 else clausenB u (n - 1)) = 0 := by
  let B := clausenB u
  let F (m j : ℕ) : ℚ := (m.choose j : ℚ) * u j
  let G (j : ℕ) : ℚ := (j : ℚ) ^ 3 * ((n + 1).choose j : ℚ) / ((n : ℚ) + 1) * u j
  have hG0 : G 0 = 0 := by simp [G]
  have hGtop : G (n + 2) = 0 := by
    simp [G, Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 2)]
  have htel : ∑ j ∈ Finset.range (n + 2), (G (j + 1) - G j) = 0 := by
    rw [Finset.sum_range_sub G (n + 2), hGtop, hG0, sub_zero]
  have hpt : ∀ j ∈ Finset.range (n + 2),
      -((n : ℚ) + 1) ^ 2 * F (n + 1) j + (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + (1 - c)) * F n j
        - (n : ℚ) ^ 2 * (if n = 0 then 0 else F (n - 1) j) = G (j + 1) - G j := by
    intro j hj
    have hjle : j ≤ n + 1 := by simp only [mem_range] at hj; omega
    have hn1_ne : (n : ℚ) + 1 ≠ 0 := by positivity
    have hFj : ((n : ℚ) + 1) * F n j = ((n : ℚ) + 1 - (j : ℚ)) * F (n + 1) j := by
      dsimp only [F]
      have h := choose_succ_mul_q n j
      have hsub : ((n + 1 - j : ℕ) : ℚ) = (n : ℚ) + 1 - (j : ℚ) := by
        rw [Nat.cast_sub hjle]; push_cast; rfl
      rw [hsub] at h
      push_cast at h
      linear_combination h * u j
    have hFpred : (n : ℚ) ^ 2 * (if n = 0 then 0 else F (n - 1) j) =
        (n : ℚ) * ((n : ℚ) - (j : ℚ)) * F n j := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [if_neg hn0]
        dsimp only [F]
        have h := choose_pred_mul_q n j (by omega)
        by_cases hjn : j ≤ n
        · have hsub : ((n - j : ℕ) : ℚ) = (n : ℚ) - (j : ℚ) := Nat.cast_sub hjn
          rw [hsub] at h
          linear_combination (n : ℚ) * h * u j
        · have hj_eq : j = n + 1 := by omega
          subst hj_eq
          simp [Nat.choose_eq_zero_of_lt (by omega : n - 1 < n + 1),
            Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
    have hGsucc : ((n : ℚ) + 1) * G (j + 1) =
        -((n : ℚ) + 1 - (j : ℚ)) * ((j : ℚ) ^ 2 + (j : ℚ) + c) * F (n + 1) j := by
      dsimp only [G, F]
      have hch := choose_succ_right_q (n + 1) j
      have hsub : ((n + 1 - j : ℕ) : ℚ) = (n : ℚ) + 1 - (j : ℚ) := by
        rw [Nat.cast_sub hjle]; push_cast; rfl
      rw [hsub] at hch
      have hch' : ((j : ℚ) + 1) * ((n + 1).choose (j + 1) : ℚ) =
          ((n : ℚ) + 1 - (j : ℚ)) * ((n + 1).choose j : ℚ) := hch
      have hu' := hu j
      have hsimp : ((n : ℚ) + 1) * (((j + 1 : ℕ) : ℚ) ^ 3 * ((n + 1).choose (j + 1) : ℚ) / ((n : ℚ) + 1) * u (j + 1)) =
          (((j : ℚ) + 1) * ((n + 1).choose (j + 1) : ℚ)) * (((j : ℚ) + 1) ^ 2 * u (j + 1)) := by
        push_cast; field_simp [hn1_ne]
      rw [hsimp, hch', hu']; ring
    have hGj : ((n : ℚ) + 1) * G j = (j : ℚ) ^ 3 * F (n + 1) j := by
      dsimp only [G, F]; field_simp [hn1_ne]
    apply mul_left_cancel₀ hn1_ne
    have hR : ((n : ℚ) + 1) * (G (j + 1) - G j) =
        (-(n + 1 - (j : ℚ)) * ((j : ℚ) ^ 2 + (j : ℚ) + c) - (j : ℚ) ^ 3) * F (n + 1) j := by
      rw [mul_sub, hGsucc, hGj]; ring
    rw [hR]
    have h1 : ((n : ℚ) + 1) * (-(n + 1 : ℚ) ^ 2 * F (n + 1) j +
        (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + (1 - c)) * F n j -
        (n : ℚ) ^ 2 * (if n = 0 then 0 else F (n - 1) j)) =
      (-(n + 1 : ℚ) ^ 3 + (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + (1 - c) - (n : ℚ) * ((n : ℚ) - (j : ℚ))) *
        ((n : ℚ) + 1 - (j : ℚ))) * F (n + 1) j := by
      rw [hFpred]
      linear_combination (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + (1 - c) - (n : ℚ) * ((n : ℚ) - (j : ℚ))) * hFj
    rw [h1]; ring
  have hsum : ∑ j ∈ Finset.range (n + 2),
      (-((n : ℚ) + 1) ^ 2 * F (n + 1) j + (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + (1 - c)) * F n j
        - (n : ℚ) ^ 2 * (if n = 0 then 0 else F (n - 1) j)) = 0 := by
    rw [Finset.sum_congr rfl hpt, htel]
  have hBn1 : ∑ j ∈ Finset.range (n + 2), F (n + 1) j = B (n + 1) := rfl
  have hBn : ∑ j ∈ Finset.range (n + 2), F n j = B n := by
    rw [Finset.sum_range_succ]
    simp [F, B, clausenB]
  have hBpred : ∑ j ∈ Finset.range (n + 2), (if n = 0 then (0 : ℚ) else F (n - 1) j) =
      if n = 0 then 0 else B (n - 1) := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [if_neg hn0]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [F, B, clausenB, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n),
        Nat.choose_eq_zero_of_lt (by omega : n - 1 < n + 1), Nat.cast_zero, zero_mul, add_zero]
      rw [show n = n - 1 + 1 by omega]; rfl
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hBn1, hBn, hBpred] at hsum
  exact hsum

private lemma seq_rec_of_ratio (h : ℕ → ℤ) (r : ℕ) (hr : 0 < r) (b : ℤ) (c : ℚ)
    (hc : (b : ℚ) / (2 * (r : ℚ)) = 1 - c)
    (hh : ∀ j : ℕ, ((j : ℚ) + 1) ^ 2 * (h (j + 1) : ℚ) =
      (r : ℚ) * ((j : ℚ) ^ 2 + (j : ℚ) + c) * (h j : ℚ))
    (s : ℕ → ℤ)
    (hs : ∀ m : ℕ, s m = (-1) ^ m * ((2 * m).choose m : ℤ) *
      ∑ j ∈ Finset.range (m + 1), (-(r : ℤ)) ^ (m - j) * ((m.choose j : ℤ) * h j))
    (n : ℕ) :
    ((n : ℤ) + 1) ^ 3 * s (n + 1) =
      (2 * (n : ℤ) + 1) * (4 * (r : ℤ) * (n : ℤ) ^ 2 + 4 * (r : ℤ) * (n : ℤ) + b) * s n -
      (2 * (r : ℤ)) ^ 2 * (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) * s (n - 1) := by
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  let u : ℕ → ℚ := fun j => (h j : ℚ) / (-(r : ℚ)) ^ j
  have hu : ∀ j : ℕ, ((j : ℚ) + 1) ^ 2 * u (j + 1) = -((j : ℚ) ^ 2 + (j : ℚ) + c) * u j := by
    intro j
    dsimp only [u]
    have hpow : (-(r : ℚ)) ^ (j + 1) = (-(r : ℚ)) ^ j * (-(r : ℚ)) := pow_succ _ j
    have hne : (-(r : ℚ)) ^ j ≠ 0 := pow_ne_zero j (neg_ne_zero.mpr hr_ne)
    rw [hpow]
    have hh' := hh j
    field_simp [hne, hr_ne]
    linear_combination -hh'
  have hBrec := clausen_B_rec u c hu n
  let B := clausenB u
  have hs_eq : ∀ m : ℕ, (s m : ℚ) = ((2 * m).choose m : ℚ) * (r : ℚ) ^ m * B m := by
    intro m
    rw [hs m]
    dsimp only [B, clausenB]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsign : (-1 : ℚ) ^ m * (-(r : ℚ)) ^ m = (r : ℚ) ^ m := by
      rw [← mul_pow]; congr 1; ring
    have hmul : ∑ j ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ m * ((2 * m).choose m : ℚ) * ((-(r : ℚ)) ^ (m - j) * ((m.choose j : ℚ) * (h j : ℚ))) =
      ∑ j ∈ Finset.range (m + 1),
        ((2 * m).choose m : ℚ) * (r : ℚ) ^ m * ((m.choose j : ℚ) * ((h j : ℚ) / (-(r : ℚ)) ^ j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := by simp only [mem_range] at hj; omega
      have hpow : (-(r : ℚ)) ^ m = (-(r : ℚ)) ^ (m - j) * (-(r : ℚ)) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjm]
      have hne : (-(r : ℚ)) ^ j ≠ 0 := pow_ne_zero j (neg_ne_zero.mpr hr_ne)
      field_simp [hne]
      rw [← hsign, hpow]; ring
    simpa [B, u, mul_assoc, Finset.mul_sum] using hmul
  have hcb_succ : ∀ m : ℕ, ((m : ℚ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by
    intro m
    have h : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      have h2 : (2 * m + 1) * (2 * m).choose m = (m + 1) * (2 * m + 1).choose m := by
        have hp := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        have hq := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
        have hpos : 0 < m.factorial * m.factorial := by positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        rw [show 2 * m - m = m by omega] at hp
        rw [show 2 * m + 1 - m = m + 1 by omega, Nat.factorial_succ m] at hq
        calc (2 * m + 1) * (2 * m).choose m * (m.factorial * m.factorial)
            = (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by ring
          _ = (2 * m + 1) * (2 * m).factorial := by rw [hp]
          _ = (2 * m + 1).factorial := (Nat.factorial_succ (2 * m)).symm
          _ = (2 * m + 1).choose m * m.factorial * ((m + 1) * m.factorial) := hq.symm
          _ = (m + 1) * (2 * m + 1).choose m * (m.factorial * m.factorial) := by ring
      have h3 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
        rwa [show 2 * m + 1 - m = m + 1 by omega] at this
      have h4 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
        Nat.choose_succ_succ (2 * m + 1) m
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, h4, h3]
      linarith
    exact_mod_cast h
  have hb_eq : (b : ℚ) = 2 * (r : ℚ) * (1 - c) := by
    have := (div_eq_iff (by positivity : 2 * (r : ℚ) ≠ 0)).mp hc
    linarith
  have hQ : ((n : ℚ) + 1) ^ 3 * (s (n + 1) : ℚ) =
      (2 * (n : ℚ) + 1) * (4 * (r : ℚ) * (n : ℚ) ^ 2 + 4 * (r : ℚ) * (n : ℚ) + (b : ℚ)) * (s n : ℚ) -
      (2 * (r : ℚ)) ^ 2 * (n : ℚ) * (4 * (n : ℚ) ^ 2 - 1) * (s (n - 1) : ℚ) := by
    have h1 : ((n : ℚ) + 1) ^ 3 * (s (n + 1) : ℚ) =
        2 * (2 * (n : ℚ) + 1) * ((2 * n).choose n : ℚ) * (r : ℚ) ^ (n + 1) * ((n : ℚ) + 1) ^ 2 * B (n + 1) := by
      rw [hs_eq (n + 1)]
      linear_combination ((n : ℚ) + 1) ^ 2 * (r : ℚ) ^ (n + 1) * B (n + 1) * hcb_succ n
    have h2 : (2 * (n : ℚ) + 1) * (4 * (r : ℚ) * (n : ℚ) ^ 2 + 4 * (r : ℚ) * (n : ℚ) + (b : ℚ)) * (s n : ℚ) =
        2 * (2 * (n : ℚ) + 1) * ((2 * n).choose n : ℚ) * (r : ℚ) ^ (n + 1) *
          (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + (1 - c)) * B n := by
      rw [hs_eq n, hb_eq, pow_succ]; ring
    have h3 : (2 * (r : ℚ)) ^ 2 * (n : ℚ) * (4 * (n : ℚ) ^ 2 - 1) * (s (n - 1) : ℚ) =
        2 * (2 * (n : ℚ) + 1) * ((2 * n).choose n : ℚ) * (r : ℚ) ^ (n + 1) *
          ((n : ℚ) ^ 2 * (if n = 0 then 0 else B (n - 1))) := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [if_neg hn0, hs_eq (n - 1)]
        have hcb_p := hcb_succ (n - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n),
          show ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
          show 2 * ((n - 1 : ℕ) : ℚ) + 1 = 2 * (n : ℚ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring] at hcb_p
        have hr_pow : (r : ℚ) ^ (n + 1) = (r : ℚ) ^ 2 * (r : ℚ) ^ (n - 1) := by
          rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
        rw [hr_pow]
        have hfac : 4 * (n : ℚ) ^ 2 - 1 = (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) := by ring
        rw [hfac]
        linear_combination -2 * (2 * (n : ℚ) + 1) * (r : ℚ) ^ 2 * (r : ℚ) ^ (n - 1) * (n : ℚ) * B (n - 1) * hcb_p
    rw [h1, h2, h3]
    linear_combination -2 * (2 * (n : ℚ) + 1) * ((2 * n).choose n : ℚ) * (r : ℚ) ^ (n + 1) * hBrec
  exact_mod_cast hQ

private lemma h_alpha_ratio (j : ℕ) :
    ((j + 1) ^ 2 : ℤ) * ((3 * (j + 1)).choose (j + 1) * (6 * (j + 1)).choose (3 * (j + 1)) : ℤ) =
      12 * (6 * (j : ℤ) + 1) * (6 * (j : ℤ) + 5) * ((3 * j).choose j * (6 * j).choose (3 * j) : ℤ) := by
  have hfac : ∀ m : ℕ, ((3 * m).choose m * (6 * m).choose (3 * m)) *
      (m.factorial * (2 * m).factorial * (3 * m).factorial) = (6 * m).factorial := fun m => by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
    rw [show 3 * m - m = 2 * m by omega] at h1
    rw [show 6 * m - 3 * m = 3 * m by omega] at h2
    calc ((3 * m).choose m * (6 * m).choose (3 * m)) *
            (m.factorial * (2 * m).factorial * (3 * m).factorial)
        = ((3 * m).choose m * m.factorial * (2 * m).factorial) *
            ((6 * m).choose (3 * m) * (3 * m).factorial) := by ring
      _ = (3 * m).factorial * ((6 * m).choose (3 * m) * (3 * m).factorial) := by rw [h1]
      _ = (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial := by ring
      _ = (6 * m).factorial := h2
  have hpos : 0 < (j + 1).factorial * (2 * (j + 1)).factorial * (3 * (j + 1)).factorial := by positivity
  have hnat : (j + 1) ^ 2 * ((3 * (j + 1)).choose (j + 1) * (6 * (j + 1)).choose (3 * (j + 1))) =
      12 * (6 * j + 1) * (6 * j + 5) * ((3 * j).choose j * (6 * j).choose (3 * j)) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hf1 := hfac (j + 1)
    have hf0 := hfac j
    have hstep : (j + 1) ^ 2 * (6 * (j + 1)).factorial =
        12 * (6 * j + 1) * (6 * j + 5) * (6 * j).factorial *
        ((j + 1) * ((2 * j + 2) * (2 * j + 1)) * ((3 * j + 3) * (3 * j + 2) * (3 * j + 1))) := by
      rw [show 6 * (j + 1) = 6 * j + 6 by omega]
      simp only [Nat.factorial_succ]; ring
    have hd : (j + 1).factorial * (2 * (j + 1)).factorial * (3 * (j + 1)).factorial =
        ((j + 1) * ((2 * j + 2) * (2 * j + 1)) * ((3 * j + 3) * (3 * j + 2) * (3 * j + 1))) *
        (j.factorial * (2 * j).factorial * (3 * j).factorial) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 3 * (j + 1) = 3 * j + 3 by omega]
      simp only [Nat.factorial_succ]; ring
    calc (j + 1) ^ 2 * ((3 * (j + 1)).choose (j + 1) * (6 * (j + 1)).choose (3 * (j + 1))) *
            ((j + 1).factorial * (2 * (j + 1)).factorial * (3 * (j + 1)).factorial)
        = (j + 1) ^ 2 * (((3 * (j + 1)).choose (j + 1) * (6 * (j + 1)).choose (3 * (j + 1))) *
            ((j + 1).factorial * (2 * (j + 1)).factorial * (3 * (j + 1)).factorial)) := by ring
      _ = (j + 1) ^ 2 * (6 * (j + 1)).factorial := by rw [hf1]
      _ = 12 * (6 * j + 1) * (6 * j + 5) * (6 * j).factorial *
            ((j + 1) * ((2 * j + 2) * (2 * j + 1)) * ((3 * j + 3) * (3 * j + 2) * (3 * j + 1))) := hstep
      _ = 12 * (6 * j + 1) * (6 * j + 5) *
            (((3 * j).choose j * (6 * j).choose (3 * j)) * (j.factorial * (2 * j).factorial * (3 * j).factorial)) *
            ((j + 1) * ((2 * j + 2) * (2 * j + 1)) * ((3 * j + 3) * (3 * j + 2) * (3 * j + 1))) := by rw [hf0]
      _ = 12 * (6 * j + 1) * (6 * j + 5) * ((3 * j).choose j * (6 * j).choose (3 * j)) *
            ((j + 1).factorial * (2 * (j + 1)).factorial * (3 * (j + 1)).factorial) := by rw [hd]; ring
  exact_mod_cast hnat

private lemma h_beta_ratio (j : ℕ) :
    ((j + 1) ^ 2 : ℤ) * ((2 * (j + 1)).choose (j + 1) * (4 * (j + 1)).choose (2 * (j + 1)) : ℤ) =
      4 * (4 * (j : ℤ) + 1) * (4 * (j : ℤ) + 3) * ((2 * j).choose j * (4 * j).choose (2 * j) : ℤ) := by
  have hfac : ∀ m : ℕ, ((2 * m).choose m * (4 * m).choose (2 * m)) *
      (m.factorial * m.factorial * (2 * m).factorial) = (4 * m).factorial := fun m => by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 4 * m by omega)
    rw [show 2 * m - m = m by omega] at h1
    rw [show 4 * m - 2 * m = 2 * m by omega] at h2
    calc ((2 * m).choose m * (4 * m).choose (2 * m)) *
            (m.factorial * m.factorial * (2 * m).factorial)
        = ((2 * m).choose m * m.factorial * m.factorial) *
            ((4 * m).choose (2 * m) * (2 * m).factorial) := by ring
      _ = (2 * m).factorial * ((4 * m).choose (2 * m) * (2 * m).factorial) := by rw [h1]
      _ = (4 * m).choose (2 * m) * (2 * m).factorial * (2 * m).factorial := by ring
      _ = (4 * m).factorial := h2
  have hpos : 0 < (j + 1).factorial * (j + 1).factorial * (2 * (j + 1)).factorial := by positivity
  have hnat : (j + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) * (4 * (j + 1)).choose (2 * (j + 1))) =
      4 * (4 * j + 1) * (4 * j + 3) * ((2 * j).choose j * (4 * j).choose (2 * j)) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hf1 := hfac (j + 1)
    have hf0 := hfac j
    have hstep : (j + 1) ^ 2 * (4 * (j + 1)).factorial =
        4 * (4 * j + 1) * (4 * j + 3) * (4 * j).factorial *
        ((j + 1) * (j + 1) * ((2 * j + 2) * (2 * j + 1))) := by
      rw [show 4 * (j + 1) = 4 * j + 4 by omega]
      simp only [Nat.factorial_succ]; ring
    have hd : (j + 1).factorial * (j + 1).factorial * (2 * (j + 1)).factorial =
        ((j + 1) * (j + 1) * ((2 * j + 2) * (2 * j + 1))) *
        (j.factorial * j.factorial * (2 * j).factorial) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega]
      simp only [Nat.factorial_succ]; ring
    calc (j + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) * (4 * (j + 1)).choose (2 * (j + 1))) *
            ((j + 1).factorial * (j + 1).factorial * (2 * (j + 1)).factorial)
        = (j + 1) ^ 2 * (((2 * (j + 1)).choose (j + 1) * (4 * (j + 1)).choose (2 * (j + 1))) *
            ((j + 1).factorial * (j + 1).factorial * (2 * (j + 1)).factorial)) := by ring
      _ = (j + 1) ^ 2 * (4 * (j + 1)).factorial := by rw [hf1]
      _ = 4 * (4 * j + 1) * (4 * j + 3) * (4 * j).factorial *
            ((j + 1) * (j + 1) * ((2 * j + 2) * (2 * j + 1))) := hstep
      _ = 4 * (4 * j + 1) * (4 * j + 3) *
            (((2 * j).choose j * (4 * j).choose (2 * j)) * (j.factorial * j.factorial * (2 * j).factorial)) *
            ((j + 1) * (j + 1) * ((2 * j + 2) * (2 * j + 1))) := by rw [hf0]
      _ = 4 * (4 * j + 1) * (4 * j + 3) * ((2 * j).choose j * (4 * j).choose (2 * j)) *
            ((j + 1).factorial * (j + 1).factorial * (2 * (j + 1)).factorial) := by rw [hd]; ring
  exact_mod_cast hnat

private lemma h_gamma_ratio (j : ℕ) :
    ((j + 1) ^ 2 : ℤ) * ((2 * (j + 1)).choose (j + 1) * (3 * (j + 1)).choose (j + 1) : ℤ) =
      3 * (3 * (j : ℤ) + 1) * (3 * (j : ℤ) + 2) * ((2 * j).choose j * (3 * j).choose j : ℤ) := by
  have hfac : ∀ m : ℕ, ((2 * m).choose m * (3 * m).choose m) *
      (m.factorial * m.factorial * m.factorial) = (3 * m).factorial := fun m => by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    rw [show 2 * m - m = m by omega] at h1
    rw [show 3 * m - m = 2 * m by omega] at h2
    calc ((2 * m).choose m * (3 * m).choose m) * (m.factorial * m.factorial * m.factorial)
        = ((2 * m).choose m * m.factorial * m.factorial) * ((3 * m).choose m * m.factorial) := by ring
      _ = (2 * m).factorial * ((3 * m).choose m * m.factorial) := by rw [h1]
      _ = (3 * m).choose m * m.factorial * (2 * m).factorial := by ring
      _ = (3 * m).factorial := h2
  have hpos : 0 < (j + 1).factorial * (j + 1).factorial * (j + 1).factorial := by positivity
  have hnat : (j + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) * (3 * (j + 1)).choose (j + 1)) =
      3 * (3 * j + 1) * (3 * j + 2) * ((2 * j).choose j * (3 * j).choose j) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hf1 := hfac (j + 1)
    have hf0 := hfac j
    have hstep : (j + 1) ^ 2 * (3 * (j + 1)).factorial =
        3 * (3 * j + 1) * (3 * j + 2) * (3 * j).factorial * ((j + 1) * (j + 1) * (j + 1)) := by
      rw [show 3 * (j + 1) = 3 * j + 3 by omega]
      simp only [Nat.factorial_succ]; ring
    have hd : (j + 1).factorial * (j + 1).factorial * (j + 1).factorial =
        ((j + 1) * (j + 1) * (j + 1)) * (j.factorial * j.factorial * j.factorial) := by
      simp only [Nat.factorial_succ]; ring
    calc (j + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) * (3 * (j + 1)).choose (j + 1)) *
            ((j + 1).factorial * (j + 1).factorial * (j + 1).factorial)
        = (j + 1) ^ 2 * (((2 * (j + 1)).choose (j + 1) * (3 * (j + 1)).choose (j + 1)) *
            ((j + 1).factorial * (j + 1).factorial * (j + 1).factorial)) := by ring
      _ = (j + 1) ^ 2 * (3 * (j + 1)).factorial := by rw [hf1]
      _ = 3 * (3 * j + 1) * (3 * j + 2) * (3 * j).factorial * ((j + 1) * (j + 1) * (j + 1)) := hstep
      _ = 3 * (3 * j + 1) * (3 * j + 2) *
            (((2 * j).choose j * (3 * j).choose j) * (j.factorial * j.factorial * j.factorial)) *
            ((j + 1) * (j + 1) * (j + 1)) := by rw [hf0]
      _ = 3 * (3 * j + 1) * (3 * j + 2) * ((2 * j).choose j * (3 * j).choose j) *
            ((j + 1).factorial * (j + 1).factorial * (j + 1).factorial) := by rw [hd]; ring
  exact_mod_cast hnat

private lemma h_delta_ratio (j : ℕ) :
    ((j + 1) ^ 2 : ℤ) * ((2 * (j + 1)).choose (j + 1) * (2 * (j + 1)).choose (j + 1) : ℤ) =
      4 * (2 * (j : ℤ) + 1) ^ 2 * ((2 * j).choose j * (2 * j).choose j : ℤ) := by
  have hcb : (j + 1) * (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1) * (2 * j).choose j := by
    have h2 : (2 * j + 1) * (2 * j).choose j = (j + 1) * (2 * j + 1).choose j := by
      have hp := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
      have hq := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j + 1 by omega)
      have hpos : 0 < j.factorial * j.factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [show 2 * j - j = j by omega] at hp
      rw [show 2 * j + 1 - j = j + 1 by omega, Nat.factorial_succ j] at hq
      calc (2 * j + 1) * (2 * j).choose j * (j.factorial * j.factorial)
          = (2 * j + 1) * ((2 * j).choose j * j.factorial * j.factorial) := by ring
        _ = (2 * j + 1) * (2 * j).factorial := by rw [hp]
        _ = (2 * j + 1).factorial := (Nat.factorial_succ (2 * j)).symm
        _ = (2 * j + 1).choose j * j.factorial * ((j + 1) * j.factorial) := hq.symm
        _ = (j + 1) * (2 * j + 1).choose j * (j.factorial * j.factorial) := by ring
    have h3 : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
      have := Nat.choose_symm (show j ≤ 2 * j + 1 by omega)
      rwa [show 2 * j + 1 - j = j + 1 by omega] at this
    have h4 : (2 * j + 2).choose (j + 1) = (2 * j + 1).choose j + (2 * j + 1).choose (j + 1) :=
      Nat.choose_succ_succ (2 * j + 1) j
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, h4, h3]; linarith
  have hnat : (j + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) * (2 * (j + 1)).choose (j + 1)) =
      4 * (2 * j + 1) ^ 2 * ((2 * j).choose j * (2 * j).choose j) := by
    calc (j + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) * (2 * (j + 1)).choose (j + 1))
        = ((j + 1) * (2 * (j + 1)).choose (j + 1)) * ((j + 1) * (2 * (j + 1)).choose (j + 1)) := by ring
      _ = (2 * (2 * j + 1) * (2 * j).choose j) * (2 * (2 * j + 1) * (2 * j).choose j) := by rw [hcb]
      _ = 4 * (2 * j + 1) ^ 2 * ((2 * j).choose j * (2 * j).choose j) := by ring
  exact_mod_cast hnat

end OMA.P_mo_447826_c2

theorem OMA.solution : type_of% @OMA.S_mo_447826_c2.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := OMA.P_mo_447826_c2.seq_rec_of_ratio
      (fun j => ((3 * j).choose j * (6 * j).choose (3 * j) : ℤ)) 432 (by decide) 744 (5 / 36)
      (by norm_num)
      (fun j => by
        have hr : (((j : ℚ) + 1) ^ 2) * (((3 * (j + 1)).choose (j + 1) * (6 * (j + 1)).choose (3 * (j + 1)) : ℤ) : ℚ) =
            12 * (6 * (j : ℚ) + 1) * (6 * (j : ℚ) + 5) * (((3 * j).choose j * (6 * j).choose (3 * j) : ℤ) : ℚ) := by
          exact_mod_cast OMA.P_mo_447826_c2.h_alpha_ratio j
        linear_combination hr)
      OMA.S_mo_447826_c2.alpha
      (fun m => by
        unfold OMA.S_mo_447826_c2.alpha; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring) n
    norm_num at h ⊢; exact h
  · have h := OMA.P_mo_447826_c2.seq_rec_of_ratio
      (fun j => ((2 * j).choose j * (4 * j).choose (2 * j) : ℤ)) 64 (by decide) 104 (3 / 16)
      (by norm_num)
      (fun j => by
        have hr : (((j : ℚ) + 1) ^ 2) * (((2 * (j + 1)).choose (j + 1) * (4 * (j + 1)).choose (2 * (j + 1)) : ℤ) : ℚ) =
            4 * (4 * (j : ℚ) + 1) * (4 * (j : ℚ) + 3) * (((2 * j).choose j * (4 * j).choose (2 * j) : ℤ) : ℚ) := by
          exact_mod_cast OMA.P_mo_447826_c2.h_beta_ratio j
        linear_combination hr)
      OMA.S_mo_447826_c2.beta
      (fun m => by
        unfold OMA.S_mo_447826_c2.beta; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring) n
    norm_num at h ⊢; exact h
  · have h := OMA.P_mo_447826_c2.seq_rec_of_ratio
      (fun j => ((2 * j).choose j * (3 * j).choose j : ℤ)) 27 (by decide) 42 (2 / 9)
      (by norm_num)
      (fun j => by
        have hr : (((j : ℚ) + 1) ^ 2) * (((2 * (j + 1)).choose (j + 1) * (3 * (j + 1)).choose (j + 1) : ℤ) : ℚ) =
            3 * (3 * (j : ℚ) + 1) * (3 * (j : ℚ) + 2) * (((2 * j).choose j * (3 * j).choose j : ℤ) : ℚ) := by
          exact_mod_cast OMA.P_mo_447826_c2.h_gamma_ratio j
        linear_combination hr)
      OMA.S_mo_447826_c2.gamma
      (fun m => by
        unfold OMA.S_mo_447826_c2.gamma; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring) n
    norm_num at h ⊢; exact h
  · have h := OMA.P_mo_447826_c2.seq_rec_of_ratio
      (fun j => ((2 * j).choose j * (2 * j).choose j : ℤ)) 16 (by decide) 24 (1 / 4)
      (by norm_num)
      (fun j => by
        have hr : (((j : ℚ) + 1) ^ 2) * (((2 * (j + 1)).choose (j + 1) * (2 * (j + 1)).choose (j + 1) : ℤ) : ℚ) =
            4 * (2 * (j : ℚ) + 1) ^ 2 * (((2 * j).choose j * (2 * j).choose j : ℤ) : ℚ) := by
          exact_mod_cast OMA.P_mo_447826_c2.h_delta_ratio j
        linear_combination hr)
      OMA.S_mo_447826_c2.delta
      (fun m => by
        unfold OMA.S_mo_447826_c2.delta; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring) n
    norm_num at h ⊢; exact h
