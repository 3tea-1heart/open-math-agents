import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the endpoint degree bounds and use an integer second-moment bound on each residual color. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ A _ f K m
  dsimp only
  intro sym cap cap2 cap3
  let a (x y : V) : ℕ := if A x y then 1 else 0
  let F (i : Fin 4) := univ.filter (fun x : V => f x = i)
  let d (x : V) := ∑ y, a x y
  let p (i j : Fin 4) := ∑ x ∈ F i, ∑ y ∈ F j, a x y
  let c (i j : Fin 4) := min m (K i+K j)
  let z := p 2 3
  let D := ∑ x, d x^2
  let J (s : ℕ) := z/s*(z+z%s)+z%s
  let correction := (J (F 2).card + J (F 3).card) - (K 2+K 3-m)*z
  let weight (x y : V) := (d x+d y)*a x y
  let W (i j : Fin 4) := ∑ x ∈ F i, ∑ y ∈ F j, weight x y
  let b (x : V) := ∑ y ∈ F 3, a x y
  let g (y : V) := ∑ x ∈ F 2, a x y
  change 2*(D+correction) ≤ ∑ i, ∑ j, c i j*p i j
  change (∀ x y, A x y → d x + d y ≤ c (f x) (f y)) at cap
  change (∀ x ∈ F 2, d x + b x ≤ K 2) at cap2
  change (∀ y ∈ F 3, d y + g y ≤ K 3) at cap3
  have reflect (x y : V) : a x y = a y x :=
    if_congr (sym x y) rfl rfl
  have splitColors (h : V → ℕ) : (∑ x, h x) = ∑ i, ∑ x ∈ F i, h x :=
    (sum_fiberwise_of_maps_to (g := f) (s := univ) (t := univ) (by simp) h).symm
  have degreeWeight : (∑ x, ∑ y, weight x y) = 2*D := by
    simp only [weight, add_mul, sum_add_distrib]
    rw [sum_comm (f := fun x y => d y * a x y)]
    simp only [← mul_sum, reflect _ _, ← pow_two, two_mul, D, d]
  have partition : (∑ i, ∑ j, W i j) = 2*D := by
    rw [← degreeWeight, splitColors (fun x => ∑ y, weight x y)]
    refine sum_congr rfl fun i _ => ?_
    simp only [W]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => (splitColors (weight x)).symm
  have block (i j : Fin 4) : W i j ≤ c i j*p i j := by
    simp only [W, p, mul_sum]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    by_cases h : A x y
    · have hc := cap x y h
      rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2] at hc
      simpa [weight, a, h] using hc
    · simp [weight, a, h]
  have gsum : (∑ y ∈ F 3, g y) = z := sum_comm
  -- The line through q² and (q+1)² lies below every integer square.
  have balancedBound (S : Finset V) (h : V → ℕ) (total : ℕ)
      (hsum : (∑ x ∈ S, h x) = total) :
      total/S.card*(total+total%S.card)+total%S.card ≤ ∑ x ∈ S, h x^2 := by
    let q := total/S.card
    let r := total%S.card
    have hsplit : total = q*S.card+r := by
      simpa only [q, r, Nat.mul_comm S.card] using (Nat.div_add_mod total S.card).symm
    have point (x : V) : (2*q+1)*h x ≤ h x^2+q*(q+1) := by
      exact_mod_cast (show (2*(q:ℤ)+1)*(h x:ℤ) ≤ (h x:ℤ)^2+(q:ℤ)*((q:ℤ)+1) by
        by_cases hle : (h x:ℤ) ≤ (q:ℤ)
        · have prod := mul_nonneg (show 0 ≤ (q:ℤ)-(h x:ℤ) by omega)
              (show 0 ≤ (q:ℤ)+1-(h x:ℤ) by omega)
          nlinarith only [prod]
        · have prod := mul_nonneg (show 0 ≤ (h x:ℤ)-(q:ℤ) by omega)
              (show 0 ≤ (h x:ℤ)-((q:ℤ)+1) by omega)
          nlinarith only [prod])
    have weighted := sum_le_sum (s := S) (fun x _ => point x)
    rw [← mul_sum, hsum, sum_add_distrib, sum_const, nsmul_eq_mul] at weighted
    have value : q*(total+r)+r+S.card*(q*(q+1)) = (2*q+1)*total := by
      rw [hsplit]
      ring
    change q*(total+r)+r ≤ ∑ x ∈ S, h x^2
    exact Nat.le_of_add_le_add_right (value.trans_le weighted)
  have bBound := balancedBound (F 2) b z rfl
  have gBound := balancedBound (F 3) g z gsum
  have residual :
      W 2 3 + (∑ x ∈ F 2, b x^2) + (∑ y ∈ F 3, g y^2) ≤ (K 2+K 3)*z := by
    have point (x y : V) (hx : x ∈ F 2) (hy : y ∈ F 3) :
        weight x y + b x*a x y + g y*a x y ≤ (K 2+K 3)*a x y := by
      by_cases h : A x y
      · have h2 := cap2 x hx
        have h3 := cap3 y hy
        simp only [weight, a, h, if_pos, mul_one]
        omega
      · simp [weight, a, h]
    have total := sum_le_sum (s := F 2) fun x hx =>
      sum_le_sum (s := F 3) fun y hy => point x y hx hy
    simp only [sum_add_distrib, ← mul_sum] at total
    rw [sum_comm (s := F 2) (t := F 3) (f := fun x y => g y*a x y)] at total
    simp only [← mul_sum] at total
    simp only [pow_two]
    exact total
  have corrected : W 2 3+correction ≤ c 2 3*z := by
    have hblock : W 2 3 ≤ c 2 3*z := block 2 3
    have hcap : c 2 3*z + (K 2+K 3-m)*z = (K 2+K 3)*z := by
      rw [← add_mul]
      congr 1
      unfold c
      omega
    dsimp only [correction, J]
    omega
  have transpose (i j : Fin 4) : W i j = W j i := by
    unfold W
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
      simp only [weight, reflect x y, Nat.add_comm (d x) (d y)]
  have revCount : p 3 2 = z := by
    unfold p z
    rw [sum_comm (s := F 3) (t := F 2)]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => reflect y x
  let extra (i j : Fin 4) : ℕ :=
    if (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) then correction else 0
  have bound (i j : Fin 4) : W i j+extra i j ≤ c i j*p i j := by
    by_cases hit : (i=2 ∧ j=3) ∨ (i=3 ∧ j=2)
    · simp only [extra, if_pos hit]
      rcases hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact corrected
      · rw [transpose 3 2, revCount, show c 3 2 = c 2 3 by simp [c, Nat.add_comm]]
        exact corrected
    · simpa [extra, hit] using block i j
  have extraSum : (∑ i, ∑ j, extra i j) = 2*correction := by
    change (∑ i, ∑ j, if (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) then correction else 0) = _
    simp [Fin.sum_univ_succ, two_mul]
  rw [mul_add, ← partition, ← extraSum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => bound i j
