import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Group weighted vertex sums by the fibers of the block map. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V B _ _ _ f r _ w
  dsimp only
  let A (i : B) : Finset V := univ.filter fun x => f x = i
  let m (i : B) (y : V) : ℕ := #((A i).filter fun x => r x y)
  change (∑ x, w (f x)) = (∑ i, (↑(#(A i)) : ℚ) * w i) ∧
    (∑ x, ∑ y, if r x y then w (f x) * w (f y) else 0) =
      ∑ i, ∑ j, (↑(∑ y ∈ A j, m i y) : ℚ) * w i * w j
  have fiber {T : Type} [AddCommMonoid T] (g : V → T) :
      (∑ x, g x) = ∑ i, ∑ x ∈ A i, g x :=
    (Finset.sum_fiberwise univ f g).symm
  constructor
  · rw [fiber]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ x ∈ A i, w (f x)) = ∑ _x ∈ A i, w i := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · have row (y : V) :
        (∑ x, if r x y then w (f x) * w (f y) else 0) =
          ∑ i, (↑(m i y) : ℚ) * w i * w (f y) := by
      rw [fiber]
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∑ x ∈ A i, if r x y then w (f x) * w (f y) else 0) =
            ∑ x ∈ A i, if r x y then w i * w (f y) else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [row]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [fiber]
    apply Finset.sum_congr rfl
    intro j _
    calc
      (∑ y ∈ A j, (↑(m i y) : ℚ) * w i * w (f y)) =
          ∑ y ∈ A j, (↑(m i y) : ℚ) * w i * w j := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [(Finset.mem_filter.mp hy).2]
      _ = _ := by rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
