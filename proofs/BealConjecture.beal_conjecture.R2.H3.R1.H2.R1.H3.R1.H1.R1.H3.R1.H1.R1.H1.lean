import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1

namespace BealBatch7_A5

private def okPair (a t : ℕ) : Bool :=
  if a % 24 == 1 && t % 2 == 0 && 0 < t && Nat.gcd a t == 1 then
    let lhs := a ^ 5
    let rhs := 2187 * t ^ 10
    if rhs < lhs then
      let d := lhs - rhs
      let r := Nat.sqrt d
      r * r != d
    else true
  else true

private theorem okAll_true : ∀ (a : Fin 301) (t : Fin 9), okPair a.val t.val = true := by
  decide +kernel

end BealBatch7_A5

open BealBatch7_A5

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro a t b ha ht hb _ hcop _ _ _ ham htm _ _ heq
  have ht_lt : t < 9 := by
    by_contra hge
    have h1 : 2187 * 9 ^ 10 ≤ 2187 * t ^ 10 := Nat.mul_le_mul_left 2187 (Nat.pow_le_pow_left (by omega) 10)
    have h2 : a ^ 5 ≤ 300 ^ 5 := Nat.pow_le_pow_left ha 5
    omega
  have hchk := okAll_true ⟨a, by omega⟩ ⟨t, ht_lt⟩
  have hcond : (a % 24 == 1 && t % 2 == 0 && 0 < t && Nat.gcd a t == 1) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨ham, htm⟩, ht⟩, hcop⟩
  have hlt : 2187 * t ^ 10 < a ^ 5 := by
    have hb2 : 0 < b ^ 2 := Nat.pow_pos hb
    omega
  have hd : a ^ 5 - 2187 * t ^ 10 = b ^ 2 := by omega
  simp only [okPair, hcond, hlt, ↓reduceIte, bne_iff_ne] at hchk
  rw [hd, Nat.pow_two, Nat.sqrt_eq] at hchk
  exact hchk rfl
