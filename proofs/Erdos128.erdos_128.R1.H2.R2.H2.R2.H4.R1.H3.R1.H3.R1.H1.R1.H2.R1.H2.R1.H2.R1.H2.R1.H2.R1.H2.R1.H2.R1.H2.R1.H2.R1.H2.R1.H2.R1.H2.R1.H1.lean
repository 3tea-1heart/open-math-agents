import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count each vertex degree once for every edge incident to that vertex. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ A _ f C
  dsimp only
  intro sym cap
  let a (x y : V) : ℕ := if A x y then 1 else 0
  let F (i : Fin 4) := univ.filter (fun x : V => f x = i)
  let d (x : V) := ∑ y, a x y
  change (∀ x y, A x y → d x + d y ≤ C (f x) (f y)) at cap
  change 2*(∑ x, d x^2) ≤ ∑ i, ∑ j, C i j * ∑ x ∈ F i, ∑ y ∈ F j, a x y
  have reflect (x y : V) : a x y = a y x := by
    unfold a
    exact if_congr (sym x y) rfl rfl
  have splitColors (g : V → ℕ) : (∑ x, g x) = ∑ i, ∑ x ∈ F i, g x :=
    (sum_fiberwise_of_maps_to (g := f) (s := univ) (t := univ) (by simp) g).symm
  have degreeWeight :
      (∑ x, ∑ y, (d x+d y)*a x y) = 2*(∑ x, d x^2) := by
    simp only [add_mul, sum_add_distrib]
    rw [sum_comm (f := fun x y => d y * a x y)]
    simp only [← mul_sum, reflect _ _, ← pow_two, two_mul, d]
  have pointwise (x y : V) : (d x+d y)*a x y ≤ C (f x) (f y)*a x y := by
    by_cases h : A x y
    · exact Nat.mul_le_mul_right _ (cap x y h)
    · simp [a, h]
  calc
    2*(∑ x,d x^2) = ∑ x, ∑ y, (d x+d y)*a x y := degreeWeight.symm
    _ ≤ ∑ x, ∑ y, C (f x) (f y)*a x y :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => pointwise x y
    _ = ∑ i, ∑ j, C i j * ∑ x ∈ F i, ∑ y ∈ F j, a x y := by
      rw [splitColors (fun x => ∑ y, C (f x) (f y)*a x y)]
      refine sum_congr rfl (fun i _ => ?_)
      simp only [mul_sum]
      rw [sum_comm (f := fun j x => ∑ y ∈ F j, C i j * a x y)]
      refine sum_congr rfl (fun x hx => ?_)
      rw [splitColors (fun y => C (f x) (f y)*a x y), (mem_filter.mp hx).2]
      exact sum_congr rfl fun j _ =>
        sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
