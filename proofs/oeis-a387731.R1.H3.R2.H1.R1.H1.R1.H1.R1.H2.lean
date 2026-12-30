import OMAReductions.R_oeis_a387731_R1_H3_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Certify the greedy choices with a bit set for the used values. When a
candidate lies above the previous term, every smaller value must fail.
For a candidate below it, only larger values below that term compete.
-/

open OMA.S_oeis_a387731

namespace GreedyParity

private def legal (p q used k : ℕ) : Bool :=
  decide (0 < k ∧ used.testBit k ≠ true ∧ Nat.gcd k p = 1 ∧ 1 < Nat.gcd k q)

private def check (p q used k : ℕ) : Bool :=
  legal p q used k && (List.range (max p k)).all fun i =>
    decide (legal p q used i = true → k < p ∧ i ≤ k)

private lemma choose_next {p q used k : ℕ} {tail : List ℕ}
    (mem : ∀ i, used.testBit i = true ↔ i ∈ p :: q :: tail)
    (pass : check p q used k = true) :
    OMA.S_oeis_a387731.next (p :: q :: tail) = k := by
  classical
  have good (i : ℕ) : legal p q used i = true ↔ ok (p :: q :: tail) p q i := by
    simp only [legal, decide_eq_true_eq, ne_eq, mem, ok]
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, good] at pass
  obtain ⟨hk, bound⟩ := pass
  have hkp : k ≠ p := fun h => hk.2.1 (List.mem_cons.mpr (Or.inl h))
  rw [OMA.S_oeis_a387731.next]
  split
  next h =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    have less := (bound i ((Finset.mem_range.mp hi).trans_le (le_max_left _ _)) hi').1
    apply le_antisymm
    · apply Finset.max'_le
      intro j hj
      obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
      exact (bound j ((Finset.mem_range.mp hj).trans_le (le_max_left _ _)) hj').2
    · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr less, hk⟩)
  next h =>
    have hpk : p < k := by
      by_contra! hle
      exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hle hkp), hk⟩⟩
    apply IsLeast.csInf_eq
    refine ⟨⟨hpk,hk⟩, ?_⟩
    rintro j ⟨_, hj⟩
    by_contra! hlt
    exact (bound j (hlt.trans_le (le_max_right _ _)) hj).1.not_ge hpk.le

private def verify (p q used n : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => check p q used k && (k % 2 == (n+4) % 2) &&
      verify k p (2^k ||| used) (n+1) ks

private lemma verify_sound (xs : List ℕ) (p q used n : ℕ) (tail : List ℕ)
    (history : hist n = p :: q :: tail)
    (mem : ∀ i, used.testBit i = true ↔ i ∈ hist n)
    (pass : verify p q used n xs = true) :
    ∀ i : ℕ, n+3 < i → i ≤ n+3+xs.length → a i % 2 = i % 2 := by
  induction xs generalizing p q used n tail with
  | nil =>
    intro i hi hu
    simp only [List.length_nil] at hu
    omega
  | cons k ks ih =>
    simp only [verify, Bool.and_eq_true, beq_iff_eq] at pass
    have hnext : hist (n+1) = k :: hist n := by
      have hmem := mem
      rw [history] at hmem
      rw [hist, history, choose_next hmem pass.1.1]
    have mem' (j : ℕ) : (2^k ||| used).testBit j = true ↔ j ∈ hist (n+1) := by
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, mem, hnext, List.mem_cons, eq_comm (a := k)]
    intro i lo hi
    rw [List.length_cons] at hi
    by_cases h : i = n+4
    · subst i
      rw [a, if_neg (by omega), show n+4-3 = n+1 by omega, hnext]
      exact pass.1.2
    · exact ih k p _ (n+1) (q :: tail) (by rw [hnext,history]) mem' pass.2 i
        (by omega) (by omega)

private def values : List ℕ :=
  [4, 9, 8, 15, 14, 5, 6, 25, 24, 35, 34, 21, 20, 7, 10, 49, 48, 77, 76, 63, 62,
   57, 56, 51, 50, 39, 38, 33, 32, 27, 26, 45, 44, 65, 64, 55, 54, 11, 12, 121,
   120, 143, 142, 117, 116, 111, 110, 93, 92, 87, 86, 81, 80, 69, 68, 23, 22, 115,
   114, 85, 84, 17, 16, 119, 118, 105, 104, 99, 98, 75, 74, 95, 94, 19, 18, 133,
   132, 91, 90, 13, 28, 169, 168, 221, 220, 153, 152, 147, 146, 141, 140, 129, 128,
   123, 122, 41, 40, 287, 286, 259, 258, 245, 244, 235, 234, 215, 214, 205, 204,
   185, 184, 175, 174, 161, 160, 189, 188, 183, 182, 177, 176, 171, 170, 159, 158,
   135, 134, 125, 124, 145, 144, 29, 30, 203, 202, 217, 216, 155, 154, 31, 36, 341,
   340, 319, 318, 275, 274, 265, 264, 53, 52, 371, 370, 357, 356, 351, 350, 339,
   338, 333, 332, 327, 326, 321, 320, 309, 308, 303, 302, 297, 296, 291, 290, 279,
   278, 273, 272, 267, 266, 261, 260, 249, 248, 243, 242, 237, 236, 231, 230, 219,
   218, 213, 212, 207, 206, 201, 200, 67, 66, 335, 334, 325, 324, 305, 304, 295,
   294, 59, 58, 413, 412, 399, 398, 393, 392, 387, 386, 381, 380, 369, 368, 363,
   362, 345, 344, 315, 314, 301, 300, 43, 42, 473, 472, 451, 450, 407, 406, 253,
   252, 209, 208, 187, 186, 289, 288, 323, 322, 285, 284, 255, 254, 225, 224, 195,
   194, 165, 164, 355, 354, 71, 70, 639, 638, 633, 632, 627, 626, 621, 620, 609,
   608, 603, 602, 597, 596, 591, 590, 579, 578, 573, 572, 567, 566, 561, 560, 549,
   548, 543, 542, 537, 536, 531, 530, 519, 518, 513, 512]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma verified : verify 3 2 (2^3 ||| (2^2 ||| 2^1)) 0 values = true := by
  decide +kernel

end GreedyParity

open GreedyParity

theorem OMA.solution : OMA.R_oeis_a387731_R1_H3_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro n lo hi _
  have initial (j : ℕ) : (2^3 ||| (2^2 ||| 2^1) : ℕ).testBit j = true ↔ j ∈ hist 0 := by
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      hist, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have length : values.length = 297 := by decide +kernel
  exact verify_sound values 3 2 _ 0 [1] rfl initial verified n (by omega) (by omega)
