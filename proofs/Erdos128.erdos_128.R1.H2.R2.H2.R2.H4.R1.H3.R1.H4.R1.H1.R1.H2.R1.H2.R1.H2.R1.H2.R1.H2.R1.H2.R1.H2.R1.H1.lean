import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Cancel the number of samples and collect the ordered edges by their endpoint classes. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G
  dsimp only
  intro quota f hf k hk
  let B (i : Fin 4) := Finset.univ.filter fun x => f x = i
  change (∀ i, k i ≤ (B i).card) → _
  intro hfit
  let w (i : Fin 4) (t : ℕ) :=
    if t ≤ k i then ((B i).card - t).choose (k i - t) else 0
  let m (i : Fin 4) := (B i).card
  let p (i : Fin 4) := max 1 (m i)
  let c (i : Fin 4) := (m i).choose (k i)
  let P (i j : Fin 4) := ∏ t, if i = t ∨ j = t then k t else p t
  let K := 2 * (Fintype.card V ^ 2 / 50 + 1)
  have hquota : K * (∏ i, c i) ≤ ∑ x, ∑ y, if G.Adj x y then
      ∏ i, w i (({x, y} ∩ B i : Finset V).card) else 0 := by
    simpa only [w, c, m, K, B, Nat.zero_le, if_true, Nat.sub_zero] using quota f k hk
  have hchoose (i : Fin 4) : m i * w i 1 = c i * k i := by
    by_cases hi : 1 ≤ k i
    · simpa only [w, m, c, if_pos hi, Nat.choose_one_right] using
        (Nat.choose_mul (n := m i) hi).symm
    · have hz : k i = 0 := by omega
      simp [w, hz]
  have hnonempty (x : V) (i : Fin 4) (hx : f x = i) : p i = m i := by
    apply max_eq_right
    change 0 < (B i).card
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hfactor (x y : V) (hxy : G.Adj x y) (i : Fin 4) :
      p i * w i (({x, y} ∩ B i : Finset V).card) =
        c i * (if f x = i ∨ f y = i then k i else p i) := by
    have hne := hf x y hxy
    by_cases hx : f x = i
    · have hy : f y ≠ i := fun h => hne (hx.trans h.symm)
      have hset : ({x, y} ∩ B i : Finset V) = {x} := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          B, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl | rfl, ha⟩
          · rfl
          · exact (hy ha).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hx⟩
      simpa only [hset, Finset.card_singleton, hx, true_or, if_true, hnonempty x i hx] using hchoose i
    · by_cases hy : f y = i
      · have hset : ({x, y} ∩ B i : Finset V) = {y} := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            B, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨rfl | rfl, ha⟩
            · exact (hx ha).elim
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hy⟩
        simpa only [hset, Finset.card_singleton, hy, or_true, if_true, hnonempty y i hy] using hchoose i
      · have hset : ({x, y} ∩ B i : Finset V) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a ha
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            B, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rcases ha with ⟨rfl | rfl, ha⟩
          · exact hx ha
          · exact hy ha
        simp [hset, w, c, m, hx, hy, Nat.mul_comm]
  have hweight (x y : V) :
      (∏ i, p i) * (if G.Adj x y then ∏ i, w i (({x, y} ∩ B i : Finset V).card) else 0) =
      (∏ i, c i) * (if G.Adj x y then P (f x) (f y) else 0) := by
    by_cases hxy : G.Adj x y
    · rw [if_pos hxy, if_pos hxy]
      simp only [P, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hfactor x y hxy i
    · simp [hxy]
  have hc : 0 < ∏ i, c i := Finset.prod_pos fun i _ => Nat.choose_pos (hfit i)
  have hmul := Nat.mul_le_mul_left (∏ i, p i) hquota
  simp only [Finset.mul_sum, hweight] at hmul
  simp only [← Finset.mul_sum] at hmul
  have hnormalized : K * (∏ i, p i) ≤ ∑ x, ∑ y, if G.Adj x y then P (f x) (f y) else 0 := by
    apply Nat.le_of_mul_le_mul_left (c := ∏ i, c i) _ hc
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
  change K * (∏ i, p i) ≤
    ∑ i, ∑ j, (∑ x ∈ B i, ((B j).filter (G.Adj x)).card) * P i j
  refine hnormalized.trans_eq ?_
  have group (a : V → ℕ) : (∑ x, a x) = ∑ i, ∑ x ∈ B i, a x := by
    symm
    exact Finset.sum_fiberwise Finset.univ f a
  calc
    _ = ∑ i, ∑ x ∈ B i, ∑ y, if G.Adj x y then P (f x) (f y) else 0 := group _
    _ = ∑ i, ∑ x ∈ B i, ∑ j, ∑ y ∈ B j, if G.Adj x y then P i j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x hx
      have hxi : f x = i := (Finset.mem_filter.mp hx).2
      rw [hxi, group]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro y hy
      have hyj : f y = j := (Finset.mem_filter.mp hy).2
      rw [hyj]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp
