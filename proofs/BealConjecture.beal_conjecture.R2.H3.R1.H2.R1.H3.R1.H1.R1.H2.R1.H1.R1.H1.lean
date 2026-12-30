import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

namespace BealBatch7_A1

private def okPair (a t : ℕ) : Bool :=
  if a % 24 == 19 && t % 2 == 0 && t % 3 != 0 && 0 < t && t * t < a && Nat.gcd a t == 1 then
    let lhs := a ^ 5
    let rhs := t ^ 10
    if rhs < lhs then
      let d := lhs - rhs
      if d % 3 == 0 then
        let q := d / 3
        let r := Nat.sqrt q
        r * r != q
      else true
    else true
  else true

private theorem okAll_true : ∀ (a : Fin 301) (t : Fin 18), okPair a.val t.val = true := by
  decide +kernel

end BealBatch7_A1

open BealBatch7_A1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a t c ha ht hc htb _ hcop _ _ hnt3 ham htm _ _ heq
  have ht_lt : t < 18 := by
    by_contra hge
    have h1 : 18 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hchk := okAll_true ⟨a, by omega⟩ ⟨t, ht_lt⟩
  have htsq : t * t < a := by simpa [Nat.pow_two] using htb
  have hcond : (a % 24 == 19 && t % 2 == 0 && t % 3 != 0 && 0 < t && t * t < a && Nat.gcd a t == 1) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨ham, htm⟩, fun h => hnt3 (Nat.dvd_of_mod_eq_zero h)⟩, ht⟩, htsq⟩, hcop⟩
  have hlt : t ^ 10 < a ^ 5 := by
    have hc2 : 0 < c ^ 2 := Nat.pow_pos hc
    omega
  have hd : a ^ 5 - t ^ 10 = 3 * c ^ 2 := by omega
  have hmod3 : (a ^ 5 - t ^ 10) % 3 = 0 := by omega
  have hq : (a ^ 5 - t ^ 10) / 3 = c ^ 2 := by omega
  simp only [okPair, hcond, hlt, hmod3, ↓reduceIte, beq_self_eq_true, bne_iff_ne] at hchk
  rw [hq, Nat.pow_two, Nat.sqrt_eq] at hchk
  exact hchk rfl
