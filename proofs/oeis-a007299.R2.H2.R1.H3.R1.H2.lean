import OMAReductions.R_oeis_a007299_R2_H2_R1_H3_R1
import Mathlib

-- Step oeis-a007299.R2.H2.R1.H3.R1.H2
-- Credit: @SultanovIlnur
-- Columns are ±1 vectors of length 4k, so every dot product is even and, for three columns,
-- x·y + x·z + y·z ≡ 0 (mod 4) (each coordinate adds 3 or -1, and 4k ≡ 0). If d = a·b ≠ 0 and
-- 4 ∣ d then d² ≥ 16 and the pairs (a,b), (b,a) give 32. Otherwise d² ≥ 4, and for each of the
-- at least 3 other columns z one of a·z, b·z is nonzero, giving 8 more over the four ordered
-- pairs (a,z), (b,z), (z,a), (z,b).

namespace OMA.AuxA007299H2

open Finset

theorem dot_even {N : ℕ} (x y : Fin N → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ i, y i = 1 ∨ y i = -1) : 2 ∣ (∑ i, x i * y i) + (N : ℤ) := by
  have h : (∑ i, x i * y i) + (N : ℤ) = ∑ i, (x i * y i + 1) := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h]
  apply Finset.dvd_sum
  intro i _
  rcases hx i with h1 | h1 <;> rcases hy i with h2 | h2 <;> rw [h1, h2] <;> norm_num

theorem dot_three {N : ℕ} (x y z : Fin N → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hz : ∀ i, z i = 1 ∨ z i = -1) :
    4 ∣ (∑ i, x i * y i) + (∑ i, x i * z i) + (∑ i, y i * z i) + (N : ℤ) := by
  have h : (∑ i, x i * y i) + (∑ i, x i * z i) + (∑ i, y i * z i) + (N : ℤ) =
      ∑ i, (x i * y i + x i * z i + y i * z i + 1) := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h]
  apply Finset.dvd_sum
  intro i _
  rcases hx i with h1 | h1 <;> rcases hy i with h2 | h2 <;> rcases hz i with h3 | h3 <;>
    rw [h1, h2, h3] <;> norm_num

theorem sq4 (x : ℤ) (h2 : 2 ∣ x) (hx : x ≠ 0) : 4 ≤ x ^ 2 := by
  obtain ⟨c, rfl⟩ := h2
  have hc : c ≠ 0 := by rintro rfl; simp at hx
  have h1 := Int.one_le_abs hc
  nlinarith [sq_abs c, abs_nonneg c]

theorem sq16 (x : ℤ) (h4 : 4 ∣ x) (hx : x ≠ 0) : 16 ≤ x ^ 2 := by
  obtain ⟨c, rfl⟩ := h4
  have hc : c ≠ 0 := by rintro rfl; simp at hx
  have h1 := Int.one_le_abs hc
  nlinarith [sq_abs c, abs_nonneg c]

theorem bound_gen {m : ℕ} (hm : 5 ≤ m) (d : Fin m → Fin m → ℤ)
    (hsymm : ∀ a b, d a b = d b a) (heven : ∀ a b, 2 ∣ d a b)
    (hthree : ∀ a b c, 4 ∣ d a b + d a c + d b c) (a0 b0 : Fin m) (hab : a0 ≠ b0)
    (hd : d a0 b0 ≠ 0) :
    32 ≤ ∑ a, ∑ b, (if a = b then 0 else (d a b) ^ 2) := by
  let F : Fin m → Fin m → ℤ := fun a b => if a = b then 0 else (d a b) ^ 2
  have hF0 : ∀ a b, 0 ≤ F a b := by
    intro a b
    show 0 ≤ (if a = b then (0 : ℤ) else (d a b) ^ 2)
    split_ifs <;> positivity
  have hFne : ∀ a b, a ≠ b → F a b = (d a b) ^ 2 := by
    intro a b h
    show (if a = b then (0 : ℤ) else (d a b) ^ 2) = _
    rw [if_neg h]
  have hb0 : b0 ∈ univ.erase a0 := mem_erase.mpr ⟨Ne.symm hab, mem_univ b0⟩
  have decomp : ∀ h : Fin m → ℤ,
      ∑ c, h c = h a0 + h b0 + ∑ c ∈ (univ.erase a0).erase b0, h c := by
    intro h
    rw [← add_sum_erase univ h (mem_univ a0), ← add_sum_erase (univ.erase a0) h hb0]
    ring
  have hZ : ∀ z ∈ (univ.erase a0).erase b0, z ≠ a0 ∧ z ≠ b0 := by
    intro z hz
    simp only [mem_erase] at hz
    exact ⟨hz.2.1, hz.1⟩
  have hcard : 3 ≤ ((univ.erase a0).erase b0).card := by
    rw [card_erase_of_mem hb0, card_erase_of_mem (mem_univ a0), card_univ, Fintype.card_fin]
    omega
  have key : F a0 b0 + F b0 a0 + ∑ z ∈ (univ.erase a0).erase b0,
      (F a0 z + F b0 z + F z a0 + F z b0) ≤ ∑ a, ∑ b, F a b := by
    rw [decomp (fun a => ∑ b, F a b), decomp (F a0), decomp (F b0)]
    have h1 : ∀ c ∈ (univ.erase a0).erase b0, F c a0 + F c b0 ≤ ∑ b, F c b := by
      intro c _
      rw [decomp (F c)]
      have := sum_nonneg (fun z (_ : z ∈ (univ.erase a0).erase b0) => hF0 c z)
      linarith
    have h2 := sum_le_sum h1
    rw [sum_add_distrib] at h2
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    linarith [hF0 a0 a0, hF0 b0 b0]
  have hFab : F a0 b0 = (d a0 b0) ^ 2 := hFne a0 b0 hab
  have hFba : F b0 a0 = (d a0 b0) ^ 2 := by rw [hFne b0 a0 (Ne.symm hab), hsymm b0 a0]
  show 32 ≤ ∑ a, ∑ b, F a b
  by_cases hA : 4 ∣ d a0 b0
  · have h16 := sq16 _ hA hd
    have hnn : 0 ≤ ∑ z ∈ (univ.erase a0).erase b0, (F a0 z + F b0 z + F z a0 + F z b0) := by
      apply sum_nonneg
      intro z _
      linarith [hF0 a0 z, hF0 b0 z, hF0 z a0, hF0 z b0]
    linarith
  · have h4 := sq4 _ (heven a0 b0) hd
    have hz8 : ∀ z ∈ (univ.erase a0).erase b0, 8 ≤ F a0 z + F b0 z + F z a0 + F z b0 := by
      intro z hz
      obtain ⟨hza, hzb⟩ := hZ z hz
      rw [hFne a0 z (Ne.symm hza), hFne b0 z (Ne.symm hzb), hFne z a0 hza, hFne z b0 hzb,
        hsymm z a0, hsymm z b0]
      have h3 := hthree a0 b0 z
      by_cases h1 : d a0 z = 0
      · have h2 : d b0 z ≠ 0 := by
          intro h2
          rw [h1, h2, add_zero, add_zero] at h3
          exact hA h3
        have := sq4 _ (heven b0 z) h2
        nlinarith [sq_nonneg (d a0 z)]
      · have := sq4 _ (heven a0 z) h1
        nlinarith [sq_nonneg (d b0 z)]
    have hs := card_nsmul_le_sum _ _ _ hz8
    rw [nsmul_eq_mul] at hs
    have hc : (3 : ℤ) ≤ (((univ.erase a0).erase b0).card : ℤ) := by exact_mod_cast hcard
    nlinarith

end OMA.AuxA007299H2

open OMA.AuxA007299H2 in
theorem OMA.solution : OMA.R_oeis_a007299_R2_H2_R1_H3_R1.H2 := by
  rintro k m hm P hP ⟨a0, b0, hab, hd⟩
  have h4k2 : (2 : ℤ) ∣ ((4 * k : ℕ) : ℤ) := ⟨2 * k, by push_cast; ring⟩
  have h4k4 : (4 : ℤ) ∣ ((4 * k : ℕ) : ℤ) := ⟨k, by push_cast; ring⟩
  exact bound_gen hm (fun a b => ∑ i, P i a * P i b)
    (fun a b => Finset.sum_congr rfl (fun i _ => mul_comm _ _))
    (fun a b => (dvd_add_left h4k2).mp
      (dot_even (fun i => P i a) (fun i => P i b) (fun i => hP i a) (fun i => hP i b)))
    (fun a b c => (dvd_add_left h4k4).mp
      (dot_three (fun i => P i a) (fun i => P i b) (fun i => P i c) (fun i => hP i a)
        (fun i => hP i b) (fun i => hP i c)))
    a0 b0 hab hd
