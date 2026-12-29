import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Apply Cauchy–Schwarz to the full degrees and residual degrees of both color classes. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ S T A _ d L K
  dsimp only
  intro lower upper
  let f (x : V) := # (T.filter (A x))
  let g (y : V) := # (S.filter fun x => A x y)
  let z := ∑ x ∈ S, f x
  let M := (∑ x ∈ S, d x^2)+(∑ y ∈ T, d y^2)
  let P := (∑ x ∈ S, f x^2)+(∑ y ∈ T, g y^2)
  let W := (∑ x ∈ S, d x*f x)+(∑ y ∈ T, d y*g y)
  let b (x y : V) : ℕ := if A x y then 1 else 0
  change 0 < z → L^2*z ≤ M*(K-L)
  intro hz
  have row (x : V) : (∑ y ∈ T, b x y) = f x := (card_filter _ _).symm
  have col (y : V) : (∑ x ∈ S, b x y) = g y := (card_filter _ _).symm
  have linear (a c : V → ℕ) :
      (∑ x ∈ S, ∑ y ∈ T, (a x*b x y+c y*b x y)) =
        (∑ x ∈ S, a x*f x)+(∑ y ∈ T, c y*g y) := by
    simp only [sum_add_distrib, ← mul_sum, row]
    rw [sum_comm (s := S) (t := T)]
    simp only [← mul_sum, col]
  have lowerSum : L*z ≤ W := by
    have h := sum_le_sum (s := S) fun x hx =>
      sum_le_sum (s := T) fun y hy => show L*b x y ≤ d x*b x y+d y*b x y by
        by_cases hxy : A x y
        · simpa [b, hxy] using lower x hx y hy hxy
        · simp [b, hxy]
    rw [linear] at h
    simpa only [← mul_sum, row, z, W] using h
  have upperSum : P ≤ (K-L)*z := by
    have h := sum_le_sum (s := S) fun x hx =>
      sum_le_sum (s := T) fun y hy => show f x*b x y+g y*b x y ≤ (K-L)*b x y by
        by_cases hxy : A x y
        · have h := upper x hx y hy hxy
          simp only [b, if_pos hxy, mul_one]
          change L+f x+g y ≤ K at h
          omega
        · simp [b, hxy]
    rw [linear] at h
    simpa only [← mul_sum, row, ← pow_two, z, P] using h
  have cauchy : W^2 ≤ M*P := by
    simpa only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, W, M, P] using
      sum_mul_sq_le_sq_mul_sq (S.disjSum T) (Sum.elim d d) (Sum.elim f g)
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    _ = (L*z)^2 := by ring
    _ ≤ W^2 := Nat.pow_le_pow_left lowerSum 2
    _ ≤ M*P := cauchy
    _ ≤ M*((K-L)*z) := Nat.mul_le_mul_left _ upperSum
    _ = _ := by ring
