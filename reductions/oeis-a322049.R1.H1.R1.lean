import OMAReductions.R_oeis_a322049_R1
import Mathlib

/-!
# Amplification along one orbit of knight-rule columns
Credit: @Zihanbubu. Source: https://oeis.org/A322049, M. F. Hasler's
record observations and Hugo Pfoertner's table. This continues
@theopavlove's R1. The numbers 11, 43, 171, 683, 2731 suggest the
map j ↦ 4j-1. No assertion about the table is used in the proof.

Only this sparse orbit has to stabilize. The second test compares two
finite rows, and can use any cofinal set of successful comparisons,
depending on the column.
-/

namespace OMA.R_oeis_a322049_R1_H1_R1

open OMA.S_oeis_a322049

def H1 : Prop :=
  ∀ m j : ℕ, 3*j = 32 * 4^m + 1 →
    ∃ K : ℕ, ∀ k ≥ K, row (k+1) j = row k j

def H2 : Prop :=
  ∀ m j : ℕ, 3*j = 32 * 4^m + 1 →
    ∀ K : ℕ, ∃ k ≥ K, 4 * row k j + (4*j-1) ≤ row (k+2) (4*j-1)

private theorem stable {j K : ℕ} (h : ∀ k ≥ K, row (k+1) j = row k j) :
    ∃ M, ∀ k ≥ M, row k j = limSeq j := by
  have hr : ∃ c M, ∀ k ≥ M, row k j = c := by
    refine ⟨row K j,K,?_⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (h k hk).trans ih
  unfold limSeq
  rw [dif_pos hr]
  exact Classical.choose_spec hr

theorem main : H1 → H2 → OMA.R_oeis_a322049_R1.H1 := by
  intro hs ha C
  have growth (m : ℕ) : ∃ j : ℕ, 0 < j ∧ 3*j = 32 * 4^m + 1 ∧ m*j ≤ limSeq j := by
    induction m with
    | zero => exact ⟨11,by decide,by decide,by simp⟩
    | succ m ih =>
      obtain ⟨j,hj,eq,hg⟩ := ih
      have eq' : 3*(4*j-1) = 32*4^(m+1)+1 := by rw [pow_succ]; omega
      obtain ⟨K,hK⟩ := hs m j eq
      obtain ⟨L,hL⟩ := hs (m+1) _ eq'
      obtain ⟨A,hA⟩ := stable hK
      obtain ⟨B,hB⟩ := stable hL
      obtain ⟨k,hk,hamp⟩ := ha m j eq (A+B)
      rw [hA k (by omega), hB (k+2) (by omega)] at hamp
      refine ⟨4*j-1,by omega,eq',?_⟩
      have ht := Nat.mul_le_mul_left m (show 4*j-1 ≤ 4*j by omega)
      rw [Nat.succ_mul]
      nlinarith
  obtain ⟨m,hm⟩ := exists_nat_gt C
  obtain ⟨j,hj,_,hg⟩ := growth m
  refine ⟨j,hj,hm.trans_le ?_⟩
  apply (le_div_iff₀ (by exact_mod_cast hj : (0:ℚ) < j)).mpr
  exact_mod_cast hg

end OMA.R_oeis_a322049_R1_H1_R1
