import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the degree-weighted vertex caps and the lower bound on edge degree sums. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ S T A _ d L K
  dsimp only
  intro lower capS capT
  let f (x : V) := # (T.filter (A x))
  let g (y : V) := # (S.filter fun x => A x y)
  let z := ∑ x ∈ S, f x
  let W := (∑ x ∈ S, d x*f x)+(∑ y ∈ T, d y*g y)
  let b (x y : V) : ℕ := if A x y then 1 else 0
  have row (x : V) : (∑ y ∈ T, b x y) = f x := (card_filter _ _).symm
  have col (y : V) : (∑ x ∈ S, b x y) = g y := (card_filter _ _).symm
  have lowerSum : L*z ≤ W := by
    have h := sum_le_sum (s := S) fun x hx =>
      sum_le_sum (s := T) fun y hy => show L*b x y ≤ d x*b x y+d y*b x y by
        by_cases hxy : A x y
        · simpa [b, hxy] using lower x hx y hy hxy
        · simp [b, hxy]
    simp only [sum_add_distrib, ← mul_sum, row] at h
    rw [sum_comm (s := S) (t := T)] at h
    simpa only [← mul_sum, col, W, z] using h
  have weightedCap (U : Finset V) (j : V → ℕ) (h : ∀ x ∈ U, d x+j x≤K) :
      (∑ x ∈ U, d x^2)+(∑ x ∈ U, d x*j x) ≤ K*(∑ x ∈ U, d x) := by
    simp only [← sum_add_distrib, mul_sum]
    exact sum_le_sum (fun x hx => calc
      d x^2+d x*j x = (d x+j x)*d x := by ring
      _ ≤ K*d x := Nat.mul_le_mul_right _ (h x hx))
  have h := Nat.add_le_add (weightedCap S f capS) (weightedCap T g capT)
  change L*z+(∑ x∈S,d x^2)+(∑ y∈T,d y^2)≤K*((∑ x∈S,d x)+(∑ y∈T,d y))
  rw [mul_add]
  dsimp only [W] at lowerSum
  omega
