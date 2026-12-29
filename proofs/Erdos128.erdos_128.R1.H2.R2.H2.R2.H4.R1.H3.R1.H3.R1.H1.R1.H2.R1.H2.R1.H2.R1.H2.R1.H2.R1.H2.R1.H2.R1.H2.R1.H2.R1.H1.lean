import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the endpoint degree bound over edges and apply Cauchy–Schwarz on each side. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ S T A _ L K
  dsimp only
  intro bound
  let f (x : V) := # (T.filter (A x))
  let g (y : V) := # (S.filter fun x => A x y)
  let z := ∑ x ∈ S, f x
  let P := ∑ x ∈ S, f x^2
  let Q := ∑ y ∈ T, g y^2
  let b (x y : V) : ℕ := if A x y then 1 else 0
  change 0 < z → L*(S.card*T.card)+(S.card+T.card)*z≤K*(S.card*T.card)
  intro hz
  have row (x : V) : (∑ y ∈ T, b x y) = f x := (card_filter _ _).symm
  have col (y : V) : (∑ x ∈ S, b x y) = g y := (card_filter _ _).symm
  have edges : (∑ y ∈ T, g y) = z := by
    simp only [← col, z, ← row]
    exact sum_comm
  have totals : L*z+P+Q ≤ K*z := by
    have point (x y : V) (hx : x ∈ S) (hy : y ∈ T) :
        L*b x y + b x y*f x + b x y*g y ≤ K*b x y := by
      by_cases h : A x y
      · simpa [b, h] using bound x hx y hy h
      · simp [b, h]
    have sumBound := sum_le_sum (s := S) fun x hx =>
      sum_le_sum (s := T) fun y hy => point x y hx hy
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, row, ← pow_two] at sumBound
    rw [sum_comm (s := S) (t := T)] at sumBound
    simp only [← sum_mul, col, ← pow_two] at sumBound
    exact sumBound
  have cauchyS : z^2 ≤ S.card*P := by
    simpa [z, P] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) f
  have cauchyT : z^2 ≤ T.card*Q := by
    simpa [Q, edges] using sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) g
  have lhs : (S.card+T.card)*z*z ≤ S.card*T.card*(P+Q) := by
    calc
      _ = T.card*z^2+S.card*z^2 := by ring
      _ ≤ T.card*(S.card*P)+S.card*(T.card*Q) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ cauchyS) (Nat.mul_le_mul_left _ cauchyT)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    _ = S.card*T.card*(L*z)+(S.card+T.card)*z*z := by ring
    _ ≤ S.card*T.card*(L*z)+S.card*T.card*(P+Q) := Nat.add_le_add_left lhs _
    _ = S.card*T.card*(L*z+P+Q) := by ring
    _ ≤ S.card*T.card*(K*z) := Nat.mul_le_mul_left _ totals
    _ = _ := by ring
