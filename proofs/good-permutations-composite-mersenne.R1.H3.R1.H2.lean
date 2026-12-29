import OMAReductions.R_good_permutations_composite_mersenne_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_good_permutations_composite_mersenne_R1_H3_R1_H2

open Finset

private def revPrefix (a : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => a (k + 1) :: revPrefix a k

private theorem prefix_step (a : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    a k :: revPrefix a (k - 1) = revPrefix a k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

private theorem prefix_get (a : ℕ → ℕ) (k i : ℕ) (hi : i < k) :
    (revPrefix a k).getD i 0 = a (k - i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [revPrefix]
    | succ i =>
      change (revPrefix a k).getD i 0 = a (k + 1 - (i + 1))
      rw [ih i (by omega)]
      congr 1
      omega

private theorem prefix_mem (a : ℕ → ℕ) (k x : ℕ) (hx : x ∈ revPrefix a k) :
    ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = x := by
  induction k with
  | zero => simp [revPrefix] at hx
  | succ k ih =>
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨k + 1, by omega, by omega, h.symm⟩
    · obtain ⟨i, hi, hik, rfl⟩ := ih h
      exact ⟨i, hi, by omega, rfl⟩

private theorem prefix_sum (a : ℕ → ℕ) (k len : ℕ) (hlen : len < k) :
    ((revPrefix a k).take len).sum = ∑ i ∈ Icc (k + 1 - len) k, a i := by
  induction len generalizing k with
  | zero => simp
  | succ len ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [revPrefix, List.take_succ_cons, List.sum_cons]
    rw [ih k (by omega)]
    have heq : k + 1 + 1 - (len + 1) = k + 1 - len := by omega
    rw [heq, sum_Icc_succ_top (by omega) a, Nat.add_comm]

private def entries : List ℕ := List.range' 1 15

private def signs : List (ℤ × ℤ) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]

private def fits (rev : List ℕ) : Bool :=
  signs.any fun (e1, e2) => entries.all fun t =>
    decide ((rev.getD (15 - t) 0 : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 16])

private def allowed (k : ℕ) (rev : List ℕ) (x : ℕ) : Bool :=
  !(rev.contains x) &&
  ([2, 4, 8].all fun d => decide (k ≤ d ∨ x % d = (rev.getD (d - 1) 0) % d)) &&
  (decide (14 < k) || ((List.range' 2 (k - 2)).all fun len =>
    decide (((x :: rev).take len).sum % len ≠ 0)))

private def go : ℕ → List ℕ → Bool
  | 0, rev => fits rev
  | n + 1, rev =>
    entries.all fun x => !allowed (15 - n) rev x || go n (x :: rev)

private theorem mem_entries (t : ℕ) : t ∈ entries ↔ 1 ≤ t ∧ t ≤ 15 := by
  simp [entries, List.mem_range'_1]
  omega

private theorem allowed_prefix (a : ℕ → ℕ)
    (ha : Set.BijOn a (Set.Icc 1 15) (Set.Icc 1 15))
    (hc : ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 15 → 1 ≤ t → t ≤ 15 →
      s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])
    (hb : ∀ s e, 2 ≤ s → s < e → e ≤ 14 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, a i)
    (k : ℕ) (hk : 1 ≤ k) (hk15 : k ≤ 15) :
    allowed k (revPrefix a (k - 1)) (a k) = true := by
  unfold allowed
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra! hm
    have hm' : a k ∈ revPrefix a (k - 1) := by simpa using hm
    obtain ⟨i, hi, hik, hai⟩ := prefix_mem a _ _ hm'
    have he := ha.injOn (show i ∈ Set.Icc 1 15 from ⟨hi, by omega⟩)
      (show k ∈ Set.Icc 1 15 from ⟨hk, hk15⟩) hai
    omega
  · intro d hd
    by_cases hkd : k ≤ d
    · exact Or.inl hkd
    right
    rw [prefix_get a (k - 1) (d - 1) (by simp at hd; omega)]
    have hdpos : 1 ≤ d := by simp at hd; omega
    have hsub : k - 1 - (d - 1) = k - d := by omega
    rw [hsub]
    have he : ∃ j : ℕ, 1 ≤ j ∧ j < 4 ∧ 2 ^ j = d := by
      simp at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨2, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
    obtain ⟨j, hj, hj4, rfl⟩ := he
    apply hc j hj hj4 k (k - 2 ^ j) hk hk15 (by omega) (by omega)
    symm
    exact (Nat.modEq_iff_dvd' (by omega)).2 (by
      rw [show k - (k - 2 ^ j) = 2 ^ j by omega])
  · by_cases hk14 : 14 < k
    · exact Or.inl hk14
    right
    intro len hl
    simp only [List.mem_range'_1] at hl
    rw [prefix_step a k hk, prefix_sum a k len (by omega)]
    have hh := hb (k + 1 - len) k (by omega) (by omega) (by omega)
    rwa [show k - (k + 1 - len) + 1 = len by omega, Nat.dvd_iff_mod_eq_zero] at hh

private theorem go_sound (a : ℕ → ℕ)
    (ha : Set.MapsTo a (Set.Icc 1 15) (Set.Icc 1 15))
    (hallowed : ∀ k, 1 ≤ k → k ≤ 15 → allowed k (revPrefix a (k - 1)) (a k) = true)
    (n : ℕ) (hn : n ≤ 15) (h : go n (revPrefix a (15 - n)) = true) :
    fits (revPrefix a 15) = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih (by omega)
    have hm : a (15 - n) ∈ entries := (mem_entries _).mpr
      (ha (show 15 - n ∈ Set.Icc 1 15 from ⟨by omega, by omega⟩))
    rw [go, List.all_eq_true] at h
    have hx := h _ hm
    rw [show 15 - (n + 1) = (15 - n) - 1 by omega,
      hallowed (15 - n) (by omega) (by omega)] at hx
    rw [prefix_step a (15 - n) (by omega)] at hx
    exact hx

-- Check the branches independently to keep kernel evaluation small.
set_option maxHeartbeats 3000000 in
private theorem slice_1 : go 14 [1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_2 : go 14 [2] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_3 : go 14 [3] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_4 : go 14 [4] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_5 : go 14 [5] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_6 : go 14 [6] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_7 : go 14 [7] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_8 : go 14 [8] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_9 : go 14 [9] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_10 : go 14 [10] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_11 : go 14 [11] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_12 : go 14 [12] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_13 : go 14 [13] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_14 : go 14 [14] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem slice_15 : go 14 [15] = true := by decide +kernel

private theorem check_all : go 15 [] = true := by
  rw [go, List.all_eq_true]
  intro x hx
  have ⟨hl, hu⟩ := (mem_entries x).mp hx
  rw [Bool.or_eq_true]
  right
  interval_cases x
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15

private theorem fits_sound (a : ℕ → ℕ) (hf : fits (revPrefix a 15) = true) :
    ∃ e1 e2 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ 15 → (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 16] := by
  rw [fits, List.any_eq_true] at hf
  obtain ⟨⟨e1, e2⟩, hs, hc⟩ := hf
  rw [List.all_eq_true] at hc
  have ht (t : ℕ) (hl : 1 ≤ t) (hu : t ≤ 15) :
      (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 16] := by
    have hm := of_decide_eq_true (hc t ((mem_entries t).mpr ⟨hl, hu⟩))
    rw [prefix_get a 15 (15 - t) (by omega), show 15 - (15 - t) = t by omega] at hm
    exact hm
  refine ⟨e1, e2, ?_, ?_, ht⟩
  all_goals
    simp [signs] at hs
    rcases hs with h | h | h | h <;> simp [h.1, h.2]

theorem checked_rigidity (a : ℕ → ℕ)
    (ha : Set.BijOn a (Set.Icc 1 15) (Set.Icc 1 15))
    (hc : ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 15 → 1 ≤ t → t ≤ 15 →
      s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])
    (hb : ∀ s e, 2 ≤ s → s < e → e ≤ 14 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, a i) :
    ∃ e1 e2 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ 15 → (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 16] := by
  apply fits_sound a
  exact go_sound a ha.mapsTo (allowed_prefix a ha hc hb) 15 (by decide) check_all

end OMA.P_good_permutations_composite_mersenne_R1_H3_R1_H2

theorem OMA.solution : OMA.R_good_permutations_composite_mersenne_R1_H3_R1.H2 := by

  exact OMA.P_good_permutations_composite_mersenne_R1_H3_R1_H2.checked_rigidity
