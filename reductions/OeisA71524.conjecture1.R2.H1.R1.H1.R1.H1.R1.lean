import OMAReductions.R_OeisA71524_conjecture1_R2_H1_R1_H1_R1
import Mathlib.Tactic

-- Reduction OeisA71524.conjecture1.R2.H1.R1.H1.R1.H1.R1 of step OeisA71524.conjecture1.R2.H1.R1.H1.R1.H1
-- Credit: @Schnuffel356

open Finset Matrix
open scoped Matrix

namespace OMA.R_OeisA71524_conjecture1_R2_H1_R1_H1_R1_H1_R1

private lemma prod_sign (n : ℕ) (M : Fin n → Fin n → ℕ) (s : Finset (Fin n)) :
    (∏ i : Fin n, ((-1 : ℤ) ^ (∑ j ∈ s, M i j) + 1))
      = if (∀ i, Even (∑ j ∈ s, M i j)) then (2 : ℤ)^n else 0 := by
  classical
  split_ifs with h
  · have h2 : ∀ i : Fin n, ((-1 : ℤ) ^ (∑ j ∈ s, M i j) + 1) = 2 := by
      intro i
      rw [(h i).neg_one_pow]
      norm_num
    calc
      (∏ i : Fin n, ((-1 : ℤ) ^ (∑ j ∈ s, M i j) + 1))
          = ∏ _i : Fin n, (2 : ℤ) := by
              apply Finset.prod_congr rfl
              intro i _hi
              exact h2 i
      _ = (2 : ℤ)^n := by simp
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have ho : Odd (∑ j ∈ s, M i j) := Nat.not_even_iff_odd.mp hi
    have hz : ((-1 : ℤ) ^ (∑ j ∈ s, M i j) + 1) = 0 := by
      rw [ho.neg_one_pow]
      norm_num
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz

private lemma kernel_reform (n : ℕ) (M : Fin n → Fin n → ℕ) :
    (∑ t ∈ (univ : Finset (Fin n)).powerset,
      ∏ j : Fin n, ((∏ i ∈ t, (-1 : ℤ) ^ M i j) + 4))
      = (2 : ℤ)^n * ∑ s ∈ (univ : Finset (Fin n)).powerset.filter
          (fun s => ∀ i, Even (∑ j ∈ s, M i j)), (4 : ℤ)^(n - s.card) := by
  classical
  have ht := OMA.R_OeisA71524_conjecture1_R2_H1_R1_H1_R1.transform M 1 4
  simp only [one_pow, one_mul] at ht
  rw [ht]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _hs
  rw [prod_sign]
  split_ifs <;> simp [mul_comm]

/-- Every nonzero kernel support has at least 2n/9 columns. -/
def H1 : Prop := ∀ n : ℕ, 15 ≤ n →
  ∀ s ∈ (univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i : Fin n,
        Even (∑ j ∈ s, if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0)),
    s.Nonempty → 2 * n ≤ 9 * s.card

/-- The binary kernel has at most 2^(n/10)+1 elements. -/
def H2 : Prop := ∀ n : ℕ, 15 ≤ n →
  ((univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i : Fin n,
        Even (∑ j ∈ s, if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0))).card ≤
    2 ^ (n / 10) + 1

/-- At most 2^(n/24) nonzero kernel supports are below the n/4 threshold. -/
def H3 : Prop := ∀ n : ℕ, 15 ≤ n →
  (((univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i : Fin n,
        Even (∑ j ∈ s, if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0))).filter
    (fun s => s.Nonempty ∧ 4 * s.card < n)).card ≤ 2 ^ (n / 24)

lemma kernel_sum_lt
    {n : ℕ} (M : Fin n → Fin n → ℕ) (hn : 15 ≤ n)
    (hwt : ∀ s ∈ (univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i, Even (∑ j ∈ s, M i j)), s.Nonempty → 2 * n ≤ 9 * s.card)
    (hcard : ((univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i, Even (∑ j ∈ s, M i j))).card ≤ 2 ^ (n / 10) + 1)
    (hshort : (((univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i, Even (∑ j ∈ s, M i j))).filter
        (fun s => s.Nonempty ∧ 4 * s.card < n)).card ≤ 2 ^ (n / 24)) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset.filter
        (fun s => ∀ i, Even (∑ j ∈ s, M i j)), (4 : ℤ) ^ (n - s.card)) <
      (4 : ℤ) ^ n + (4 : ℤ) ^ (n - n / 5 + 1) := by
  classical
  let K : Finset (Finset (Fin n)) :=
    (univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i, Even (∑ j ∈ s, M i j))
  have hwtK : ∀ s ∈ K, s.Nonempty → 2 * n ≤ 9 * s.card := by
    intro s hs hne
    exact hwt s hs hne
  have hcardK : K.card ≤ 2 ^ (n / 10) + 1 := hcard
  have hshortK : (K.filter (fun s => s.Nonempty ∧ 4 * s.card < n)).card ≤ 2 ^ (n / 24) := hshort
  have hempty : (∅ : Finset (Fin n)) ∈ K := by
    dsimp only [K]
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    intro i
    simp
  let L := K.erase ∅
  let S := L.filter (fun s => 4 * s.card < n)
  let H := L.filter (fun s => ¬ 4 * s.card < n)
  have hLcard : L.card ≤ 2 ^ (n / 10) := by
    dsimp only [L]
    rw [Finset.card_erase_of_mem hempty]
    have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨∅, hempty⟩
    omega
  have hScard : S.card ≤ 2 ^ (n / 24) := by
    refine le_trans (Finset.card_le_card ?_) hshortK
    intro s hs
    dsimp only [S, L] at hs
    rw [Finset.mem_filter] at hs
    obtain ⟨hsL, hsmall⟩ := hs
    have hne : s.Nonempty := by
      have hne0 : s ≠ ∅ := (Finset.mem_erase.mp hsL).1
      exact Finset.nonempty_iff_ne_empty.mpr hne0
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_of_mem_erase hsL, hne, hsmall⟩
  have hSterm : ∀ s ∈ S, (4 : ℤ) ^ (n - s.card) ≤ (4 : ℤ) ^ (7 * n / 9) := by
    intro s hs
    dsimp only [S, L] at hs
    rw [Finset.mem_filter] at hs
    obtain ⟨hsL, _⟩ := hs
    have hsK : s ∈ K := Finset.mem_of_mem_erase hsL
    have hne : s.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hsL).1
    have hlow : 2 * n ≤ 9 * s.card := hwtK s hsK hne
    have hexp : n - s.card ≤ 7 * n / 9 := by omega
    exact pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 4) hexp
  have hSsum : (∑ s ∈ S, (4 : ℤ) ^ (n - s.card)) ≤
      (2 : ℤ) ^ (n / 24) * (4 : ℤ) ^ (7 * n / 9) := by
    have hle : (∑ s ∈ S, (4 : ℤ) ^ (n - s.card)) ≤
        (S.card : ℤ) * (4 : ℤ) ^ (7 * n / 9) := by
      calc
        (∑ s ∈ S, (4 : ℤ) ^ (n - s.card))
            ≤ ∑ _s ∈ S, (4 : ℤ) ^ (7 * n / 9) := Finset.sum_le_sum hSterm
        _ = (S.card : ℤ) * (4 : ℤ) ^ (7 * n / 9) := by simp
    have hcardz : (S.card : ℤ) ≤ ((2 ^ (n / 24) : ℕ) : ℤ) := by exact_mod_cast hScard
    have hpowpos : (0 : ℤ) ≤ (4 : ℤ) ^ (7 * n / 9) := by positivity
    calc
      (∑ s ∈ S, (4 : ℤ) ^ (n - s.card))
          ≤ (S.card : ℤ) * (4 : ℤ) ^ (7 * n / 9) := hle
      _ ≤ ((2 ^ (n / 24) : ℕ) : ℤ) * (4 : ℤ) ^ (7 * n / 9) :=
            mul_le_mul_of_nonneg_right hcardz hpowpos
      _ = (2 : ℤ) ^ (n / 24) * (4 : ℤ) ^ (7 * n / 9) := by norm_num
  have hexpS : n / 24 + 2 * (7 * n / 9) ≤ 2 * (n - n / 5) := by omega
  have hSbound : (2 : ℤ) ^ (n / 24) * (4 : ℤ) ^ (7 * n / 9) ≤
      (4 : ℤ) ^ (n - n / 5) := by
    have hL : (2 : ℤ) ^ (n / 24) * (4 : ℤ) ^ (7 * n / 9) =
        (2 : ℤ) ^ (n / 24 + 2 * (7 * n / 9)) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    have hR : (4 : ℤ) ^ (n - n / 5) = (2 : ℤ) ^ (2 * (n - n / 5)) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [hL, hR]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hexpS
  have hHterm : ∀ s ∈ H, (4 : ℤ) ^ (n - s.card) ≤ (4 : ℤ) ^ (3 * n / 4) := by
    intro s hs
    dsimp only [H, L] at hs
    rw [Finset.mem_filter] at hs
    obtain ⟨hsL, hlarge⟩ := hs
    have hle : n ≤ 4 * s.card := by omega
    have hexp : n - s.card ≤ 3 * n / 4 := by omega
    exact pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 4) hexp
  have hHsum : (∑ s ∈ H, (4 : ℤ) ^ (n - s.card)) ≤
      (2 : ℤ) ^ (n / 10) * (4 : ℤ) ^ (3 * n / 4) := by
    have hle : (∑ s ∈ H, (4 : ℤ) ^ (n - s.card)) ≤
        (H.card : ℤ) * (4 : ℤ) ^ (3 * n / 4) := by
      calc
        (∑ s ∈ H, (4 : ℤ) ^ (n - s.card))
            ≤ ∑ _s ∈ H, (4 : ℤ) ^ (3 * n / 4) := Finset.sum_le_sum hHterm
        _ = (H.card : ℤ) * (4 : ℤ) ^ (3 * n / 4) := by simp
    have hHL : H ⊆ L := by
      intro s hs
      rw [Finset.mem_filter] at hs
      exact hs.1
    have hHcardL : H.card ≤ L.card := Finset.card_le_card hHL
    have hHcard : H.card ≤ 2 ^ (n / 10) := le_trans hHcardL hLcard
    have hcardz : (H.card : ℤ) ≤ ((2 ^ (n / 10) : ℕ) : ℤ) := by exact_mod_cast hHcard
    have hpowpos : (0 : ℤ) ≤ (4 : ℤ) ^ (3 * n / 4) := by positivity
    calc
      (∑ s ∈ H, (4 : ℤ) ^ (n - s.card))
          ≤ (H.card : ℤ) * (4 : ℤ) ^ (3 * n / 4) := hle
      _ ≤ ((2 ^ (n / 10) : ℕ) : ℤ) * (4 : ℤ) ^ (3 * n / 4) :=
            mul_le_mul_of_nonneg_right hcardz hpowpos
      _ = (2 : ℤ) ^ (n / 10) * (4 : ℤ) ^ (3 * n / 4) := by norm_num
  have hexp2 : n / 10 + 2 * (3 * n / 4) ≤ 2 * (n - n / 5) := by omega
  have hHbound : (2 : ℤ) ^ (n / 10) * (4 : ℤ) ^ (3 * n / 4) ≤
      (4 : ℤ) ^ (n - n / 5) := by
    have hL : (2 : ℤ) ^ (n / 10) * (4 : ℤ) ^ (3 * n / 4) =
        (2 : ℤ) ^ (n / 10 + 2 * (3 * n / 4)) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    have hR : (4 : ℤ) ^ (n - n / 5) = (2 : ℤ) ^ (2 * (n - n / 5)) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [hL, hR]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hexp2
  have hLsplit : (∑ s ∈ L, (4 : ℤ) ^ (n - s.card)) =
      (∑ s ∈ S, (4 : ℤ) ^ (n - s.card)) +
        (∑ s ∈ H, (4 : ℤ) ^ (n - s.card)) := by
    dsimp only [S, H]
    exact (Finset.sum_filter_add_sum_filter_not L (fun s => 4 * s.card < n)
      (fun s => (4 : ℤ) ^ (n - s.card))).symm
  have hLbound : (∑ s ∈ L, (4 : ℤ) ^ (n - s.card)) <
      (4 : ℤ) ^ (n - n / 5 + 1) := by
    rw [hLsplit]
    have hSle : (∑ s ∈ S, (4 : ℤ) ^ (n - s.card)) ≤ (4 : ℤ) ^ (n - n / 5) :=
      le_trans hSsum hSbound
    have hHle : (∑ s ∈ H, (4 : ℤ) ^ (n - s.card)) ≤ (4 : ℤ) ^ (n - n / 5) :=
      le_trans hHsum hHbound
    have hsumle : (∑ s ∈ S, (4 : ℤ) ^ (n - s.card)) +
        (∑ s ∈ H, (4 : ℤ) ^ (n - s.card)) ≤
        2 * (4 : ℤ) ^ (n - n / 5) := by linarith
    have hstrict : (2 : ℤ) * (4 : ℤ) ^ (n - n / 5) <
        (4 : ℤ) ^ (n - n / 5 + 1) := by
      have hpow : (4 : ℤ) ^ (n - n / 5 + 1) =
          (4 : ℤ) ^ (n - n / 5) * 4 := by rw [pow_succ]
      rw [hpow]
      have hpos : (0 : ℤ) < (4 : ℤ) ^ (n - n / 5) := by positivity
      linarith
    exact lt_of_le_of_lt hsumle hstrict
  have hsplitK : (∑ s ∈ K, (4 : ℤ) ^ (n - s.card)) =
      (4 : ℤ) ^ n + ∑ s ∈ L, (4 : ℤ) ^ (n - s.card) := by
    dsimp only [L]
    rw [← Finset.add_sum_erase _ _ hempty]
    simp
  rw [hsplitK]
  linarith

private lemma target_of_kernel_bound
    (h : ∀ n : ℕ, 15 ≤ n →
      (∑ s ∈ (univ : Finset (Fin n)).powerset.filter
        (fun s => ∀ i : Fin n,
          Even (∑ j ∈ s, if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0)),
        (4 : ℤ)^(n - s.card)) <
        (4 : ℤ)^n + (4 : ℤ)^(n - n/5 + 1)) :
    OMA.R_OeisA71524_conjecture1_R2_H1_R1_H1_R1.H1 := by
  intro n hn
  let M : Fin n → Fin n → ℕ := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  dsimp only
  change (∑ t ∈ (univ : Finset (Fin n)).powerset,
      ∏ j : Fin n, ((∏ i ∈ t, (-1 : ℤ) ^ M i j) + 4)) <
    2^n * (4^n + 4^(n - n/5 + 1))
  rw [kernel_reform n M]
  have hh : (∑ s ∈ (univ : Finset (Fin n)).powerset.filter
        (fun s => ∀ i, Even (∑ j ∈ s, M i j)), (4 : ℤ)^(n - s.card)) <
      (4 : ℤ)^n + (4 : ℤ)^(n - n/5 + 1) := by
    simpa only [M] using h n hn
  have hnpos : (0 : ℤ) < (2 : ℤ)^n := by positivity
  exact mul_lt_mul_of_pos_left hh hnpos

theorem main : H1 → H2 → H3 → OMA.R_OeisA71524_conjecture1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  apply target_of_kernel_bound
  intro n hn
  let M : Fin n → Fin n → ℕ := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  have hwt : ∀ s ∈ (univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i, Even (∑ j ∈ s, M i j)), s.Nonempty → 2 * n ≤ 9 * s.card := by
    intro s hs hne
    exact h1 n hn s (by simpa only [M] using hs) hne
  have hcard : ((univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i, Even (∑ j ∈ s, M i j))).card ≤ 2 ^ (n / 10) + 1 := by
    exact h2 n hn
  have hshort : (((univ : Finset (Fin n)).powerset.filter
      (fun s => ∀ i, Even (∑ j ∈ s, M i j))).filter
        (fun s => s.Nonempty ∧ 4 * s.card < n)).card ≤ 2 ^ (n / 24) := by
    exact h3 n hn
  have hres := kernel_sum_lt M hn hwt hcard hshort
  simpa only [M] using hres

end OMA.R_OeisA71524_conjecture1_R2_H1_R1_H1_R1_H1_R1
