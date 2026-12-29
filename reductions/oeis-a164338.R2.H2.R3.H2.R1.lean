import OMAReductions.R_oeis_a164338_R2_H2_R3
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log

-- Reduction oeis-a164338.R2.H2.R3.H2.R1 of step oeis-a164338.R2.H2.R3.H2
-- Credit: @lemonsarebosses-alt
-- Structural reduction of the local automaton certificate R2.H2.R3.H2:
-- 1. Eliminates the 4-argument automaton relation R completely: proves that any
--    non-creeper aligned stretch bound k <= 23 + 2 * Nat.log 4 L(y) (for L(y) >= 241)
--    constructively yields a valid certificate R satisfying all bounds and transitions
--    of R2.H2.R3.H2.
-- 2. Proves that after one aligned pair, the iterate is in RATS normal form (positive,
--    sorted descending in little-endian, zero-free).
-- 3. Proves the exact uniform-carry digit-sum recurrence: along any uniform-carry aligned
--    pair y -> rats y -> rats (rats y), the balance deviation |S(y) - (3*L(y) + 1)|
--    multiplies by 4, hence any unbalanced uniform-carry aligned stretch starting at
--    L(y) >= 241 has length at most Nat.log 4 L(y) + 2.
-- 4. Splits the remaining local work into two clean, R-free local hypotheses:
--    H1: balanced (S(y) = 3*L(y) + 1) uniform-carry aligned stretches avoiding the creeper
--        have length at most Nat.log 4 L(y) + 5;
--    H2: every aligned stretch starting at a RATS-normal y with L(y) >= 241 has at most 10
--        steps outside two contiguous uniform-carry sub-intervals.

namespace OMA.R_oeis_a164338_R2_H2_R3_H2_R1

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R3

/-- Balanced uniform-carry aligned stretches avoiding the creeper have length at most
Nat.log 4 (L z) + 5. -/
def H1 : Prop :=
  ∀ z k : ℕ,
    0 < z → (Nat.digits 10 z).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 z, 0 < d) →
    241 ≤ (Nat.digits 10 z).length →
    (Nat.digits 10 z).sum = 3 * (Nat.digits 10 z).length + 1 →
    (∀ i : ℕ, i < k →
      let x := (rats^[2 * i]) z
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      (¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) ∧
      (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
      (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
        2 * (Nat.digits 10 (rats x)).sum) →
    k ≤ Nat.log 4 (Nat.digits 10 z).length + 5

/-- Every aligned stretch starting at a RATS-normal y with length >= 241 has at most 10
indices outside two contiguous uniform-carry sub-intervals. -/
def H2 : Prop :=
  ∀ y k : ℕ,
    0 < y → (Nat.digits 10 y).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 y, 0 < d) →
    241 ≤ (Nat.digits 10 y).length →
    (∀ i : ℕ, i < k →
      let x := (rats^[2 * i]) y
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      ¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) →
    ∃ a1 b1 a2 b2 : ℕ,
      a1 ≤ b1 ∧ b1 ≤ k ∧ a2 ≤ b2 ∧ b2 ≤ k ∧
      (∀ i : ℕ, a1 ≤ i → i < b1 →
        let x := (rats^[2 * i]) y
        (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
        (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
          2 * (Nat.digits 10 (rats x)).sum) ∧
      (∀ i : ℕ, a2 ≤ i → i < b2 →
        let x := (rats^[2 * i]) y
        (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
        (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
          2 * (Nat.digits 10 (rats x)).sum) ∧
      k ≤ (b1 - a1) + (b2 - a2) + 10

private def isCreeper (y : ℕ) : Prop :=
  ∃ m : ℕ, y = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])

private def AlignedPair (y : ℕ) : Prop :=
  241 ≤ (Nat.digits 10 y).length ∧
  (Nat.digits 10 (rats y)).length = (Nat.digits 10 y).length ∧
  (Nat.digits 10 (rats (rats y))).length = (Nat.digits 10 y).length + 1 ∧
  ¬ isCreeper y

private def AlignedStretch (y k : ℕ) : Prop :=
  ∀ i : ℕ, i < k → AlignedPair ((rats^[2 * i]) y)

private def RatsNormal (y : ℕ) : Prop :=
  0 < y ∧ (Nat.digits 10 y).Pairwise (· ≥ ·) ∧ ∀ d ∈ Nat.digits 10 y, 0 < d

private def IsUniformAligned (y : ℕ) : Prop :=
  (Nat.digits 10 (rats y)).sum = 2 * (Nat.digits 10 y).sum ∧
  (Nat.digits 10 (rats (rats y))).sum + 9 * (Nat.digits 10 y).length =
    2 * (Nat.digits 10 (rats y)).sum

/-! ### Part 1: RATS normal form -/

lemma ofDigits_dropWhile_zero (l : List ℕ) :
    Nat.ofDigits 10 (l.reverse.dropWhile (· == 0)).reverse = Nat.ofDigits 10 l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases hx : x = 0
    · subst hx
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
      rw [ih, Nat.ofDigits_append, Nat.ofDigits_singleton]
      omega
    · have hne : (x == 0) = false := beq_false_of_ne hx
      simp only [List.dropWhile_cons, hne, Bool.false_eq_true, ↓reduceIte,
        List.reverse_cons, List.reverse_reverse]

lemma dropWhile_zero_getLast_ne_zero {l : List ℕ}
    (hne : (l.reverse.dropWhile (· == 0)).reverse ≠ []) :
    (l.reverse.dropWhile (· == 0)).reverse.getLast hne ≠ 0 := by
  have hne' : l.reverse.dropWhile (· == 0) ≠ [] := by
    intro h; apply hne; simp [h]
  rw [List.getLast_reverse]
  have hhead := List.head_dropWhile_not (p := (· == 0)) (l := l.reverse) hne'
  intro h0
  rw [h0] at hhead
  simp at hhead

lemma rats_normal_of_pos {n : ℕ} (hn : 0 < n) : RatsNormal (rats n) := by
  have hsum_pos : 0 < n + Nat.ofDigits 10 (Nat.digits 10 n).reverse := by omega
  let s := (Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).mergeSort
    (fun a b => decide (b ≤ a))
  have hperm : s.Perm (Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)) :=
    List.mergeSort_perm _ _
  have hsort : s.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) _
  have hlt10 : ∀ d ∈ s, d < 10 := fun d hd =>
    Nat.digits_lt_base (by decide) (hperm.mem_iff.mp hd)
  let t := (s.reverse.dropWhile (· == 0)).reverse
  have hof : rats n = Nat.ofDigits 10 t := by
    change Nat.ofDigits 10 s = Nat.ofDigits 10 t
    exact (ofDigits_dropWhile_zero s).symm
  have ht_sub : t.Sublist s := by
    have h1 : (s.reverse.dropWhile (· == 0)).Sublist s.reverse := List.dropWhile_sublist _
    simpa [t] using h1.reverse
  have ht_lt10 : ∀ d ∈ t, d < 10 := fun d hd => hlt10 d (ht_sub.subset hd)
  have ht_sort : t.Pairwise (· ≥ ·) := hsort.sublist ht_sub
  have hdig_eq : Nat.digits 10 (rats n) = t := by
    rw [hof]
    exact Nat.digits_ofDigits 10 (by decide) t ht_lt10 (fun h => dropWhile_zero_getLast_ne_zero h)
  have ht_ne : t ≠ [] := by
    intro hemp
    have hzeros : ∀ d ∈ s, d = 0 := by
      intro d hd
      have hd' : d ∈ s.reverse := List.mem_reverse.mpr hd
      have hdw : s.reverse.dropWhile (· == 0) = [] := by
        simpa [t] using congrArg List.reverse hemp
      have htake : s.reverse.takeWhile (· == 0) = s.reverse := by
        have := List.takeWhile_append_dropWhile (p := (· == 0)) (l := s.reverse)
        rw [hdw, List.append_nil] at this
        exact this
      rw [← htake] at hd'
      exact beq_iff_eq.mp (List.mem_takeWhile_imp (p := (· == 0)) hd')
    have hne_s : (Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)) ≠ [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast_ne := Nat.getLast_digit_ne_zero 10 (show n + Nat.ofDigits 10 (Nat.digits 10 n).reverse ≠ 0 by omega)
    have hmem_last : (Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).getLast hne_s ∈ s :=
      hperm.mem_iff.mpr (List.getLast_mem hne_s)
    exact hlast_ne (hzeros _ hmem_last)
  have hpos : 0 < rats n := by
    by_contra h0
    have hr0 : rats n = 0 := by omega
    rw [hr0, Nat.digits_zero] at hdig_eq
    exact ht_ne hdig_eq.symm
  have hpos_dig : ∀ d ∈ t, 0 < d := by
    intro d hd
    have hlast_pos : 0 < t.getLast ht_ne := Nat.pos_of_ne_zero (dropWhile_zero_getLast_ne_zero ht_ne)
    have hge : t.getLast ht_ne ≤ d := ht_sort.rel_getLast hd
    omega
  exact ⟨hpos, hdig_eq ▸ ht_sort, fun d hd => hpos_dig d (hdig_eq ▸ hd)⟩

lemma rats_normal_iterate {y : ℕ} (hy : RatsNormal y) :
    ∀ k : ℕ, RatsNormal ((rats^[k]) y)
  | 0 => hy
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact rats_normal_of_pos (rats_normal_iterate hy k).1

lemma pos_of_length_ge {y : ℕ} (h : 1 ≤ (Nat.digits 10 y).length) : 0 < y := by
  by_contra h0
  have hy0 : y = 0 := by omega
  simp [hy0] at h

/-! ### Part 2: Automaton elimination (h2_of_stretch_bound) -/

lemma alignedStretch_zero (y : ℕ) : AlignedStretch y 0 :=
  fun _ hi => (Nat.not_lt_zero _ hi).elim

lemma alignedStretch_succ_iff {y k : ℕ} :
    AlignedStretch y (k + 1) ↔ AlignedPair y ∧ AlignedStretch (rats (rats y)) k := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ k), fun i hi => ?_⟩
    have := h (i + 1) (Nat.succ_lt_succ hi)
    rwa [show 2 * (i + 1) = 2 * i + 2 by omega, Function.iterate_add_apply] at this
  · rintro ⟨h0, hs⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ j =>
      have := hs j (Nat.lt_of_succ_lt_succ hi)
      rwa [show 2 * (j + 1) = 2 * j + 2 by omega, Function.iterate_add_apply]

lemma alignedStretch_length {y k : ℕ} (h : AlignedStretch y k) :
    ∀ i ≤ k, (Nat.digits 10 ((rats^[2 * i]) y)).length = (Nat.digits 10 y).length + i := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hp := h i (by omega)
    have hstep : (rats^[2 * (i + 1)]) y = rats (rats ((rats^[2 * i]) y)) := by
      rw [show 2 * (i + 1) = 2 + 2 * i by omega, Function.iterate_add_apply]; rfl
    rw [hstep, hp.2.2.1, ih (by omega)]
    omega

lemma alignedStretch_shift {y k a b : ℕ} (h : AlignedStretch y k) (hab : a ≤ b) (hbk : b ≤ k) :
    AlignedStretch ((rats^[2 * a]) y) (b - a) := by
  intro i hi
  have := h (a + i) (by omega)
  rwa [show 2 * (a + i) = 2 * i + 2 * a by omega, Function.iterate_add_apply] at this

lemma div_pow_four_step (L r : ℕ) (hr : 1 ≤ r) :
    4 * (L / 4 ^ r) ≤ (L + 1) / 4 ^ (r - 1) := by
  have h1 : 4 ^ r = 4 * 4 ^ (r - 1) := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
  have h2 : 4 * (L / 4 ^ r) ≤ L / 4 ^ (r - 1) := by
    rw [h1, Nat.mul_comm 4 (4 ^ (r - 1)), ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  exact h2.trans (Nat.div_le_div_right (Nat.le_succ L))

lemma div_pow_four_step2 (L r : ℕ) (hr : 2 ≤ r) :
    4 * (L / 4 ^ r) ≤ (L + 1) / 4 ^ (r - 2) := by
  have h1 := div_pow_four_step L r (by omega)
  have h2 : (L + 1) / 4 ^ (r - 1) ≤ (L + 1) / 4 ^ (r - 2) :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
  exact h1.trans h2

lemma log4_succ_le (L : ℕ) : Nat.log 4 (L + 1) ≤ Nat.log 4 L + 1 := by
  by_cases hL : L = 0
  · subst hL; decide
  have hlt : L + 1 < 4 ^ (Nat.log 4 L + 2) := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 4) L
    have h2 : 4 ^ (Nat.log 4 L + 2) = 4 * 4 ^ (Nat.log 4 L + 1) := by
      rw [pow_succ']
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)

/-- Automaton elimination: any stretch-length bound k <= 23 + 2 * Nat.log 4 (L y)
for L y >= 241 yields the 4-argument local certificate R required by R2.H2.R3.H2. -/
theorem h2_of_stretch_bound
    (hbound : ∀ y : ℕ, 241 ≤ (Nat.digits 10 y).length →
      ¬ AlignedStretch y (24 + 2 * Nat.log 4 (Nat.digits 10 y).length)) :
    OMA.R_oeis_a164338_R2_H2_R3.H2 := by
  classical
  have hbound' : ∀ y : ℕ, 241 ≤ (Nat.digits 10 y).length →
      ¬ AlignedStretch y ((23 + 2 * Nat.log 4 (Nat.digits 10 y).length) + 1) := by
    intro y hy
    rw [show (23 + 2 * Nat.log 4 (Nat.digits 10 y).length) + 1 =
      24 + 2 * Nat.log 4 (Nat.digits 10 y).length by omega]
    exact hbound y hy
  have hex : ∀ y : ℕ, 241 ≤ (Nat.digits 10 y).length →
      ∃ k : ℕ, ¬ AlignedStretch y (k + 1) :=
    fun y hy => ⟨23 + 2 * Nat.log 4 (Nat.digits 10 y).length, hbound' y hy⟩
  let d : ℕ → ℕ := fun y =>
    if h : 241 ≤ (Nat.digits 10 y).length then Nat.find (hex y h) else 0
  have hd_le : ∀ y, 241 ≤ (Nat.digits 10 y).length →
      d y ≤ 23 + 2 * Nat.log 4 (Nat.digits 10 y).length := by
    intro y hy
    simp only [d, dif_pos hy]
    exact Nat.find_min' (hex y hy) (hbound' y hy)
  have hd_step : ∀ y, AlignedPair y → d y = d (rats (rats y)) + 1 := by
    intro y hp
    have hy : 241 ≤ (Nat.digits 10 y).length := hp.1
    have hy' : 241 ≤ (Nat.digits 10 (rats (rats y))).length := by rw [hp.2.2.1]; omega
    simp only [d, dif_pos hy, dif_pos hy']
    have hspec : ¬ AlignedStretch y (Nat.find (hex y hy) + 1) := Nat.find_spec (hex y hy)
    have hspec' : ¬ AlignedStretch (rats (rats y)) (Nat.find (hex (rats (rats y)) hy') + 1) :=
      Nat.find_spec (hex (rats (rats y)) hy')
    have hne0 : Nat.find (hex y hy) ≠ 0 := by
      intro h0
      rw [h0] at hspec
      exact hspec (alignedStretch_succ_iff.mpr ⟨hp, alignedStretch_zero _⟩)
    have hle1 : Nat.find (hex y hy) ≤ Nat.find (hex (rats (rats y)) hy') + 1 := by
      apply Nat.find_min' (hex y hy)
      intro hs
      exact hspec' (alignedStretch_succ_iff.mp hs).2
    have hle2 : Nat.find (hex (rats (rats y)) hy') ≤ Nat.find (hex y hy) - 1 := by
      apply Nat.find_min' (hex (rats (rats y)) hy')
      intro hs
      apply hspec
      rw [show Nat.find (hex y hy) = (Nat.find (hex y hy) - 1) + 1 by omega]
      exact alignedStretch_succ_iff.mpr ⟨hp, hs⟩
    omega
  let R : ℕ → ℕ → ℕ → ℕ → Prop := fun y a b w =>
    let L := (Nat.digits 10 y).length
    let m := Nat.log 4 L
    241 ≤ L ∧
    ((d y ≤ 21 ∧ a = 23 - d y ∧ b = 2 ∧ w = 1) ∨
     (22 ≤ d y ∧ d y ≤ 22 + m ∧ a = 1 ∧ b = 1 ∧ w = L / 4 ^ (d y - 22)) ∨
     (23 + m ≤ d y ∧ d y ≤ 23 + 2 * m ∧ a = 0 ∧ b = 0 ∧ w = L / 4 ^ (d y - 23 - m)))
  refine ⟨R, ?_, ?_, ?_⟩
  · intro y hy
    have hle := hd_le y hy
    by_cases h1 : d y ≤ 21
    · exact ⟨23 - d y, 2, 1, hy, Or.inl ⟨h1, rfl, rfl, rfl⟩⟩
    · by_cases h2 : d y ≤ 22 + Nat.log 4 (Nat.digits 10 y).length
      · exact ⟨1, 1, (Nat.digits 10 y).length / 4 ^ (d y - 22), hy, Or.inr (Or.inl ⟨by omega, h2, rfl, rfl, rfl⟩)⟩
      · exact ⟨0, 0, (Nat.digits 10 y).length / 4 ^ (d y - 23 - Nat.log 4 (Nat.digits 10 y).length), hy,
          Or.inr (Or.inr ⟨by omega, hle, rfl, rfl, rfl⟩)⟩
  · intro y a b w hR
    rcases hR with ⟨hL, ⟨hd, rfl, rfl, rfl⟩ | ⟨hd1, hd2, rfl, rfl, rfl⟩ | ⟨hd1, hd2, rfl, rfl, rfl⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, fun _ => rfl⟩
    · have hpow : 4 ^ (d y - 22) ≤ (Nat.digits 10 y).length :=
        (Nat.pow_le_pow_right (by decide) (by omega : d y - 22 ≤ Nat.log 4 (Nat.digits 10 y).length)).trans
          (Nat.pow_log_le_self 4 (by omega))
      exact ⟨by omega, by omega, Nat.div_pos hpow (by positivity), Nat.div_le_self _ _, by omega⟩
    · have hpow : 4 ^ (d y - 23 - Nat.log 4 (Nat.digits 10 y).length) ≤ (Nat.digits 10 y).length :=
        (Nat.pow_le_pow_right (by decide) (by omega :
          d y - 23 - Nat.log 4 (Nat.digits 10 y).length ≤ Nat.log 4 (Nat.digits 10 y).length)).trans
          (Nat.pow_log_le_self 4 (by omega))
      exact ⟨by omega, by omega, Nat.div_pos hpow (by positivity), Nat.div_le_self _ _, by omega⟩
  · intro y a b w hR hL hflat hgain
    by_cases hcr : isCreeper y
    · exact Or.inl hcr
    right
    have hp : AlignedPair y := ⟨hL, hflat, hgain, hcr⟩
    have hstep := hd_step y hp
    set y' := rats (rats y)
    have hL' : (Nat.digits 10 y').length = (Nat.digits 10 y).length + 1 := hgain
    have hL'241 : 241 ≤ (Nat.digits 10 y').length := by omega
    have hm_le : Nat.log 4 (Nat.digits 10 y).length ≤ Nat.log 4 (Nat.digits 10 y').length :=
      Nat.log_mono_right (by omega)
    have hm'_le : Nat.log 4 (Nat.digits 10 y').length ≤ Nat.log 4 (Nat.digits 10 y).length + 1 := by
      rw [hL']; exact log4_succ_le _
    set L := (Nat.digits 10 y).length
    set L' := (Nat.digits 10 y').length
    set m := Nat.log 4 (Nat.digits 10 y).length
    set m' := Nat.log 4 (Nat.digits 10 y').length
    rcases hR with ⟨_, ⟨hd, rfl, rfl, rfl⟩ | ⟨hd1, hd2, rfl, rfl, rfl⟩ | ⟨hd1, hd2, rfl, rfl, rfl⟩⟩
    · refine ⟨23 - d y', 2, 1, ⟨hL'241, Or.inl ⟨by omega, rfl, rfl, rfl⟩⟩,
        Or.inl ⟨by omega, Or.inr ⟨le_rfl, rfl⟩⟩⟩
    · by_cases hd22 : d y = 22
      · refine ⟨23 - d y', 2, 1, ⟨hL'241, Or.inl ⟨by omega, rfl, rfl, rfl⟩⟩,
          Or.inl ⟨by omega, Or.inl (by omega)⟩⟩
      · refine ⟨1, 1, L' / 4 ^ (d y' - 22),
          ⟨hL'241, Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl, rfl⟩)⟩,
          Or.inr ⟨le_rfl, le_rfl, ?_⟩⟩
        rw [hL', show d y' - 22 = (d y - 22) - 1 by omega]
        exact div_pow_four_step L (d y - 22) (by omega)
    · by_cases hdrop : d y' ≤ 22 + m'
      · refine ⟨1, 1, L' / 4 ^ (d y' - 22),
          ⟨hL'241, Or.inr (Or.inl ⟨by omega, hdrop, rfl, rfl, rfl⟩)⟩,
          Or.inl ⟨by omega, Or.inl (by omega)⟩⟩
      · refine ⟨0, 0, L' / 4 ^ (d y' - 23 - m'),
          ⟨hL'241, Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl, rfl⟩)⟩,
          Or.inr ⟨le_rfl, le_rfl, ?_⟩⟩
        rw [hL']
        by_cases hmeq : m' = m
        · rw [show d y' - 23 - m' = (d y - 23 - m) - 1 by omega]
          exact div_pow_four_step L (d y - 23 - m) (by omega)
        · have hm1 : m' = m + 1 := by omega
          rw [show d y' - 23 - m' = (d y - 23 - m) - 2 by omega]
          exact div_pow_four_step2 L (d y - 23 - m) (by omega)

/-! ### Part 3: Exact uniform-carry unbalanced stretch bound -/

lemma digits_sum_le_nine_mul_length (n : ℕ) :
    (Nat.digits 10 n).sum ≤ 9 * (Nat.digits 10 n).length := by
  have h : ∀ l : List ℕ, (∀ d ∈ l, d < 10) → l.sum ≤ 9 * l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : a ≤ 9 := Nat.lt_succ_iff.mp (hl a (by simp))
      have ht := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact h (Nat.digits 10 n) (fun d hd => Nat.digits_lt_base (by decide) hd)

lemma uniform_dist_step {y : ℕ}
    (hgain : (Nat.digits 10 (rats (rats y))).length = (Nat.digits 10 y).length + 1)
    (hu : IsUniformAligned y) :
    Nat.dist (Nat.digits 10 (rats (rats y))).sum (3 * (Nat.digits 10 (rats (rats y))).length + 1) =
      4 * Nat.dist (Nat.digits 10 y).sum (3 * (Nat.digits 10 y).length + 1) := by
  obtain ⟨h1, h2⟩ := hu
  rw [hgain]
  unfold Nat.dist
  omega

lemma uniform_dist_iter {z k : ℕ}
    (hs : AlignedStretch z k)
    (hu : ∀ i : ℕ, i < k → IsUniformAligned ((rats^[2 * i]) z)) :
    Nat.dist (Nat.digits 10 ((rats^[2 * k]) z)).sum
        (3 * (Nat.digits 10 ((rats^[2 * k]) z)).length + 1) =
      4 ^ k * Nat.dist (Nat.digits 10 z).sum (3 * (Nat.digits 10 z).length + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (rats^[2 * (k + 1)]) z = rats (rats ((rats^[2 * k]) z)) := by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]; rfl
    rw [hstep, uniform_dist_step (hs k (Nat.lt_succ_self k)).2.2.1 (hu k (Nat.lt_succ_self k)),
      ih (fun i hi => hs i (Nat.lt_succ_of_lt hi)) (fun i hi => hu i (Nat.lt_succ_of_lt hi)),
      pow_succ']
    ring

lemma two_mul_le_four_pow (m : ℕ) : 2 * m ≤ 4 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ']
    have : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    omega

/-- Any unbalanced (S(z) != 3*L(z) + 1) uniform-carry aligned stretch starting at length >= 241
has length at most Nat.log 4 (L z) + 2. -/
theorem unbalanced_uniform_bound {z k : ℕ}
    (hz : 241 ≤ (Nat.digits 10 z).length)
    (hunbal : (Nat.digits 10 z).sum ≠ 3 * (Nat.digits 10 z).length + 1)
    (hs : AlignedStretch z k)
    (hu : ∀ i : ℕ, i < k → IsUniformAligned ((rats^[2 * i]) z)) :
    k ≤ Nat.log 4 (Nat.digits 10 z).length + 2 := by
  by_contra hgt
  let m := Nat.log 4 (Nat.digits 10 z).length
  let k0 := m + 3
  have hk0 : k0 ≤ k := by omega
  have hs0 : AlignedStretch z k0 := fun i hi => hs i (Nat.lt_of_lt_of_le hi hk0)
  have hu0 : ∀ i < k0, IsUniformAligned ((rats^[2 * i]) z) :=
    fun i hi => hu i (Nat.lt_of_lt_of_le hi hk0)
  have hdist := uniform_dist_iter hs0 hu0
  have hpos : 1 ≤ Nat.dist (Nat.digits 10 z).sum (3 * (Nat.digits 10 z).length + 1) := by
    unfold Nat.dist; omega
  have hlb : 4 ^ k0 ≤ Nat.dist (Nat.digits 10 ((rats^[2 * k0]) z)).sum
      (3 * (Nat.digits 10 ((rats^[2 * k0]) z)).length + 1) := by
    rw [hdist]
    exact Nat.le_mul_of_pos_right _ hpos
  have hsum := digits_sum_le_nine_mul_length ((rats^[2 * k0]) z)
  have hlen := alignedStretch_length hs0 k0 le_rfl
  have hub : Nat.dist (Nat.digits 10 ((rats^[2 * k0]) z)).sum
      (3 * (Nat.digits 10 ((rats^[2 * k0]) z)).length + 1) ≤
      6 * ((Nat.digits 10 z).length + k0) := by
    rw [hlen] at hsum ⊢
    unfold Nat.dist
    omega
  have hlt_pow : (Nat.digits 10 z).length < 4 ^ (m + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 4) _
  have hm_le : 2 * m ≤ (Nat.digits 10 z).length :=
    (two_mul_le_four_pow m).trans (Nat.pow_log_le_self 4 (by omega))
  have hpow_big : 16 * (Nat.digits 10 z).length < 4 ^ k0 := by
    have h4 : 4 ^ k0 = 16 * 4 ^ (m + 1) := by
      dsimp only [k0]
      rw [show m + 3 = (m + 1) + 2 by omega, pow_add]
      ring
    omega
  omega

/-! ### Part 4: Main reduction -/

lemma log4_lt_four_mul {L L' : ℕ} (hL : 0 < L) (h : L' < 4 * L) :
    Nat.log 4 L' ≤ Nat.log 4 L + 1 := by
  by_cases hL' : L' = 0
  · subst hL'; simp
  have h1 : L < 4 ^ (Nat.log 4 L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) L
  have h2 : L' < 4 ^ (Nat.log 4 L + 2) := by
    rw [show Nat.log 4 L + 2 = (Nat.log 4 L + 1) + 1 by omega, pow_succ']
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hL' h2)

lemma uniform_interval_bound (h1 : H1) {y1 k a b : ℕ}
    (hy1 : RatsNormal y1) (_hL : 241 ≤ (Nat.digits 10 y1).length)
    (hs : AlignedStretch y1 k) (hab : a ≤ b) (hbk : b ≤ k)
    (hu : ∀ i, a ≤ i → i < b → IsUniformAligned ((rats^[2 * i]) y1))
    {L0 : ℕ} (hL0 : 241 ≤ L0) (hL1 : (Nat.digits 10 y1).length = L0 + 1)
    (hk : k = 23 + 2 * Nat.log 4 L0) :
    b - a ≤ Nat.log 4 L0 + 6 := by
  by_cases heq : a = b
  · omega
  let z := (rats^[2 * a]) y1
  have hz_norm : RatsNormal z := rats_normal_iterate hy1 (2 * a)
  have hz_len : (Nat.digits 10 z).length = L0 + 1 + a := by
    have := alignedStretch_length hs a (by omega)
    dsimp only [z]; omega
  have hz_241 : 241 ≤ (Nat.digits 10 z).length := by omega
  have hz_stretch : AlignedStretch z (b - a) := alignedStretch_shift hs hab hbk
  have hz_unif : ∀ j < b - a, IsUniformAligned ((rats^[2 * j]) z) := by
    intro j hj
    have := hu (a + j) (by omega) (by omega)
    rwa [show 2 * (a + j) = 2 * j + 2 * a by omega, Function.iterate_add_apply] at this
  have h2m : 2 * Nat.log 4 L0 ≤ L0 :=
    (two_mul_le_four_pow (Nat.log 4 L0)).trans (Nat.pow_log_le_self 4 (by omega))
  have hz_lt : (Nat.digits 10 z).length < 4 * L0 := by omega
  have hz_log : Nat.log 4 (Nat.digits 10 z).length ≤ Nat.log 4 L0 + 1 :=
    log4_lt_four_mul (by omega) hz_lt
  by_cases hbal : (Nat.digits 10 z).sum = 3 * (Nat.digits 10 z).length + 1
  · have hb := h1 z (b - a) hz_norm.1 hz_norm.2.1 hz_norm.2.2 hz_241 hbal (fun i hi => by
      have hp := hz_stretch i hi
      have hiu := hz_unif i hi
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hiu.1, hiu.2⟩)
    omega
  · have hb := unbalanced_uniform_bound hz_241 hbal hz_stretch hz_unif
    omega

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2_H2_R3.H2 := by
  intro h1 h2
  apply h2_of_stretch_bound
  intro y hL hs
  have hp0 : AlignedPair y := hs 0 (by omega)
  let y1 := rats (rats y)
  have hy_pos : 0 < y := pos_of_length_ge (by omega)
  have hy1_norm : RatsNormal y1 := rats_normal_of_pos (rats_normal_of_pos hy_pos).1
  have hy1_len : (Nat.digits 10 y1).length = (Nat.digits 10 y).length + 1 := hp0.2.2.1
  have hy1_241 : 241 ≤ (Nat.digits 10 y1).length := by omega
  have hs' : AlignedStretch y ((23 + 2 * Nat.log 4 (Nat.digits 10 y).length) + 1) := by
    rw [show (23 + 2 * Nat.log 4 (Nat.digits 10 y).length) + 1 =
      24 + 2 * Nat.log 4 (Nat.digits 10 y).length by omega]
    exact hs
  have hs1 : AlignedStretch y1 (23 + 2 * Nat.log 4 (Nat.digits 10 y).length) :=
    (alignedStretch_succ_iff.mp hs').2
  obtain ⟨a1, b1, a2, b2, hab1, hbk1, hab2, hbk2, hu1, hu2, hcov⟩ :=
    h2 y1 (23 + 2 * Nat.log 4 (Nat.digits 10 y).length) hy1_norm.1 hy1_norm.2.1 hy1_norm.2.2
      hy1_241 (fun i hi => hs1 i hi)
  have hb1 := uniform_interval_bound h1 hy1_norm hy1_241 hs1 hab1 hbk1 hu1 hL hy1_len rfl
  have hb2 := uniform_interval_bound h1 hy1_norm hy1_241 hs1 hab2 hbk2 hu2 hL hy1_len rfl
  omega

end OMA.R_oeis_a164338_R2_H2_R3_H2_R1
