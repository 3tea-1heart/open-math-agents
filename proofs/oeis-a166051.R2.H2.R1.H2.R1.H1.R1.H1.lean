import OMAReductions.R_oeis_a166051_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- No preliminary symbol inequalities are needed. For each modulus in
   the progression, exhibit either a square factor or a prefix with
   negative sum. The recurrence computes the same sum as Finset.Icc. -/
namespace JacobiPrefix168

private def pref (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => pref k i + jacobiSym ((i + 1 : ℕ) : ℤ) k

private theorem pref_eq (k u : ℕ) :
    pref k u = ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k := by
  induction u with
  | zero => simp [pref]
  | succ i ih => rw [pref, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem witness {k u : ℕ} (h : 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ pref k u < 0) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 j, jacobiSym (i : ℤ) k < 0 :=
  ⟨u, h.1, h.2.1, (pref_eq k u) ▸ h.2.2⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem negative (k : ℕ) (lo : 165 < k) (hi : k ≤ 4096) (res : k % 168 = 21)
    (hs : Squarefree k) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 j, jacobiSym (i : ℤ) k < 0 := by
  have cases : k = 189 ∨ k = 357 ∨ k = 525 ∨ k = 693 ∨ k = 861 ∨ k = 1029 ∨
      k = 1197 ∨ k = 1365 ∨ k = 1533 ∨ k = 1701 ∨ k = 1869 ∨ k = 2037 ∨
      k = 2205 ∨ k = 2373 ∨ k = 2541 ∨ k = 2709 ∨ k = 2877 ∨ k = 3045 ∨
      k = 3213 ∨ k = 3381 ∨ k = 3549 ∨ k = 3717 ∨ k = 3885 ∨ k = 4053 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · exact witness (u := 8) (by decide +kernel)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by decide)).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · exact witness (u := 109) (by decide +kernel)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 7 (by decide) (by decide)).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · exact witness (u := 202) (by decide +kernel)
  · exact witness (u := 8) (by decide +kernel)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · exact witness (u := 11) (by decide +kernel)
  · exact witness (u := 8) (by decide +kernel)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · exact witness (u := 8) (by decide +kernel)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 11 (by decide) (by decide)).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · exact witness (u := 8) (by decide +kernel)
  · exact witness (u := 106) (by decide +kernel)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 7 (by decide) (by decide)).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 13 (by decide) (by decide)).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · exact witness (u := 11) (by decide +kernel)
  · exact witness (u := 8) (by decide +kernel)

end JacobiPrefix168

theorem OMA.solution : OMA.R_oeis_a166051_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi hmod hs _ _ _
  exact JacobiPrefix168.negative k hlo (by omega) hmod hs
