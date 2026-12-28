import OMAReductions.R_oeis_a263429_R1
import Mathlib

namespace OMA.R_oeis_a263429_R1_H1_R2

private theorem rowIdentity (p : ℕ) (hp : Nat.Prime p) (lo : 5 ≤ p) :
    2 + p ^ 2 * (∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2) =
      2 * Nat.choose (2 * p - 1) (p - 1) := by
  have middle : p ^ 2 * (∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2) =
      ∑ i ∈ Finset.range (p - 1), (p.choose (i + 1)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h := Finset.mem_range.mp hi
    have dv : p ∣ p.choose (i + 1) := hp.dvd_choose_self (by omega) (by omega)
    rw [← mul_pow, Nat.mul_div_cancel' dv]
  have inner := Finset.sum_range_succ' (fun i => (p.choose i) ^ 2) (p - 1)
  rw [show p - 1 + 1 = p by omega, Nat.choose_zero_right, one_pow] at inner
  have row := Nat.sum_range_choose_sq p
  rw [Finset.sum_range_succ, Nat.choose_self, one_pow, inner] at row
  have symm : (2 * p - 1).choose (p - 1) = (2 * p - 1).choose p := by
    have h := Nat.choose_symm (show p ≤ 2 * p - 1 by omega)
    rw [show 2 * p - 1 - p = p - 1 by omega] at h
    exact h
  have pascal := Nat.choose_succ_succ (2 * p - 1) (p - 1)
  simp only [Nat.succ_eq_add_one] at pascal
  rw [show 2 * p - 1 + 1 = 2 * p by omega, show p - 1 + 1 = p by omega] at pascal
  rw [middle]
  omega

/-- Compare the squared reduced row with a reciprocal-square power sum. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 1 →
    p ^ 3 ∣ (∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2) +
      2 * ∑ i ∈ Finset.range (p - 1), (i + 1) ^ (p ^ 2 * (p - 1) - 2)

/-- Nonvanishing expressed solely by ordinary integer powers. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 1 →
    ¬ p ^ 3 ∣ 2 * ∑ i ∈ Finset.range (p - 1), (i + 1) ^ (p ^ 2 * (p - 1) - 2)

theorem main : H1 → H2 → OMA.R_oeis_a263429_R1.H1 := by
  intro transfer obstruction p hp lo residue h
  by_cases small : p = 5
  · subst p
    exact (by decide : ¬ Nat.choose (2 * 5 - 1) (5 - 1) ≡ 1 [MOD 5 ^ 5]) h
  have big : 7 ≤ p := by omega
  let S := ∑ i ∈ Finset.range (p - 1), (p.choose (i + 1) / p) ^ 2
  have cong : 2 + p ^ 2 * S ≡ 2 [MOD p ^ 5] := by
    rw [show 2 + p ^ 2 * S = 2 * Nat.choose (2 * p - 1) (p - 1) from rowIdentity p hp lo]
    simpa only [mul_one] using h.mul_left 2
  have div : p ^ 5 ∣ p ^ 2 * S := by
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.modEq_iff_dvd' (Nat.le_add_right 2 (p ^ 2 * S))).mp cong.symm
  rw [show p ^ 5 = p ^ 2 * p ^ 3 by ring] at div
  have ds : p ^ 3 ∣ S := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < p ^ 2) div
  exact obstruction p hp big residue ((Nat.dvd_add_right ds).mp (transfer p hp big residue))

end OMA.R_oeis_a263429_R1_H1_R2
