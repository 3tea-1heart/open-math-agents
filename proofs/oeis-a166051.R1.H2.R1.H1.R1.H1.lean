import OMAReductions.R_oeis_a166051_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- No preliminary symbol inequalities are needed. For each modulus in
   the progression, exhibit either a square factor or a prefix with
   negative sum. The recurrence computes the same sum as Finset.Icc. -/
namespace JacobiPrefix24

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
private theorem negative (k : ℕ) (lo : 165 < k) (hi : k ≤ 1024) (res : k % 24 = 13)
    (hs : Squarefree k) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 j, jacobiSym (i : ℤ) k < 0 := by
  have cases : k = 181 ∨ k = 205 ∨ k = 229 ∨ k = 253 ∨ k = 277 ∨ k = 301 ∨
      k = 325 ∨ k = 349 ∨ k = 373 ∨ k = 397 ∨ k = 421 ∨ k = 445 ∨
      k = 469 ∨ k = 493 ∨ k = 517 ∨ k = 541 ∨ k = 565 ∨ k = 589 ∨
      k = 613 ∨ k = 637 ∨ k = 661 ∨ k = 685 ∨ k = 709 ∨ k = 733 ∨
      k = 757 ∨ k = 781 ∨ k = 805 ∨ k = 829 ∨ k = 853 ∨ k = 877 ∨
      k = 901 ∨ k = 925 ∨ k = 949 ∨ k = 973 ∨ k = 997 ∨ k = 1021 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness (u := 31) (by decide +kernel)
  · exact witness (u := 44) (by decide +kernel)
  · exact witness (u := 35) (by decide +kernel)
  · exact witness (u := 56) (by decide +kernel)
  · exact witness (u := 61) (by decide +kernel)
  · exact witness (u := 51) (by decide +kernel)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by decide)).elim
  · exact witness (u := 11) (by decide +kernel)
  · exact witness (u := 79) (by decide +kernel)
  · exact witness (u := 7) (by decide +kernel)
  · exact witness (u := 71) (by decide +kernel)
  · exact witness (u := 76) (by decide +kernel)
  · exact witness (u := 59) (by decide +kernel)
  · exact witness (u := 7) (by decide +kernel)
  · exact witness (u := 7) (by decide +kernel)
  · exact witness (u := 73) (by decide +kernel)
  · exact witness (u := 8) (by decide +kernel)
  · exact witness (u := 74) (by decide +kernel)
  · exact witness (u := 15) (by decide +kernel)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 7 (by decide) (by decide)).elim
  · exact witness (u := 103) (by decide +kernel)
  · exact witness (u := 8) (by decide +kernel)
  · exact witness (u := 97) (by decide +kernel)
  · exact witness (u := 7) (by decide +kernel)
  · exact witness (u := 43) (by decide +kernel)
  · exact witness (u := 131) (by decide +kernel)
  · exact witness (u := 153) (by decide +kernel)
  · exact witness (u := 35) (by decide +kernel)
  · exact witness (u := 7) (by decide +kernel)
  · exact witness (u := 15) (by decide +kernel)
  · exact witness (u := 11) (by decide +kernel)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by decide)).elim
  · exact witness (u := 159) (by decide +kernel)
  · exact witness (u := 8) (by decide +kernel)
  · exact witness (u := 7) (by decide +kernel)
  · exact witness (u := 159) (by decide +kernel)

end JacobiPrefix24

theorem OMA.solution : OMA.R_oeis_a166051_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi hmod hs _ _
  exact JacobiPrefix24.negative k hlo (by omega) hmod hs
