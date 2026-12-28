import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound weighted incidences directly and by counting their complement. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ A d m b L U h
  apply le_min
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => Nat.mul_le_mul_right _ (h x hx).2.1
  · have hm (x : V) (hx : x ∈ A) : m x ≤ b := (h x hx).2.2
    have hcount :
        (∑ x ∈ A, (b - m x)) + (∑ x ∈ A, m x) = #A * b := by
      rw [← Finset.sum_add_distrib]
      calc
        (∑ x ∈ A, (b - m x + m x)) = ∑ _x ∈ A, b :=
          Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hm x hx)
        _ = #A * b := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    have hcount' : #A * b - (∑ x ∈ A, m x) = ∑ x ∈ A, (b - m x) := by
      omega
    apply Nat.le_sub_of_add_le
    rw [hcount', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    calc
      d x * m x + L * (b - m x) ≤ d x * m x + d x * (b - m x) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (h x hx).1) _
      _ = b * d x := by rw [← Nat.mul_add, Nat.add_sub_of_le (hm x hx), Nat.mul_comm]
