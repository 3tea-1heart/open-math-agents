import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic.Ring

namespace BealBatch8_18a

private def okX (k : ℕ) : Bool :=
  if 0 < k && k % 2 == 0 then
    let v := 145964630126953125 * k ^ 20 + 4
    let r := Nat.sqrt v
    r * r != v
  else true

private theorem okAll : ∀ k : Fin 61, okX k.val = true := by
  decide +kernel

end BealBatch8_18a

open BealBatch8_18a

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b t ha u x y _ _ _ _ _ _ haxy hxy _ _ _ _ _ _ hx2 _ _ hy240 _ _ _ _ _ _ _ _ hy5 _
  have hxy_ne : x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hxy; omega
  obtain ⟨k0, hk0⟩ := hx2
  have hx_abs : 2 ≤ x.natAbs := by
    have hk0_ne : k0 ≠ 0 := by intro h; subst h; exact hxy_ne (by omega)
    have h1 : x.natAbs = 2 * k0.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hk0
    have : 1 ≤ k0.natAbs := Int.natAbs_pos.mpr hk0_ne
    omega
  have habs : a = 5 * x.natAbs * y.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs haxy
  have hy_le : y.natAbs ≤ 30 := by
    by_contra hgt
    have : 5 * 2 * 31 ≤ 5 * x.natAbs * y.natAbs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5 hx_abs) (by omega)
    omega
  have hy1 : y = 1 := by omega
  subst hy1
  have hx_pos : 0 < x := by omega
  have hx_le : x ≤ 60 := by omega
  have hsq_z : (2 * (b : ℤ) - 854296875 * x ^ 10) ^ 2 = 145964630126953125 * x ^ 20 + 4 := by
    have h1 : (1 : ℤ) = (b : ℤ) ^ 2 - 854296875 * (b : ℤ) * x ^ 10 + 145964630126953125 * x ^ 20 := by
      simpa using hy5
    calc (2 * (b : ℤ) - 854296875 * x ^ 10) ^ 2
        = 4 * ((b : ℤ) ^ 2 - 854296875 * (b : ℤ) * x ^ 10 + 145964630126953125 * x ^ 20) +
          145964630126953125 * x ^ 20 := by ring
      _ = 145964630126953125 * x ^ 20 + 4 := by rw [← h1]; ring
  set n := (2 * (b : ℤ) - 854296875 * x ^ 10).natAbs
  set k := x.natAbs
  have hk_eq : (k : ℤ) = x := Int.natAbs_of_nonneg (by omega)
  have hsq_n : n ^ 2 = 145964630126953125 * k ^ 20 + 4 := by
    have h1 : ((n : ℤ)) ^ 2 = 145964630126953125 * (k : ℤ) ^ 20 + 4 := by
      rw [Int.natAbs_sq, hk_eq]; exact hsq_z
    exact_mod_cast h1
  have hk_lt : k < 61 := by omega
  have hchk := okAll ⟨k, hk_lt⟩
  have hcond : (0 < k && k % 2 == 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  simp only [okX, hcond, ↓reduceIte, bne_iff_ne] at hchk
  rw [← hsq_n, Nat.pow_two, Nat.sqrt_eq] at hchk
  exact hchk rfl
