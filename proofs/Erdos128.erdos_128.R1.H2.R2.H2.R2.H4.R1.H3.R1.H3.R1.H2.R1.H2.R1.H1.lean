import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Swap two labels on a closed set to compare the sizes of its color classes. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G hc
  let cost (c : G.Coloring (Fin 4)) : ℕ := ∑ x, (c x).val
  let P (k : ℕ) : Prop := ∃ c : G.Coloring (Fin 4), cost c = k
  obtain ⟨c₀⟩ := hc
  have hex : ∃ k, P k := ⟨cost c₀, c₀, rfl⟩
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  refine ⟨c, ?_⟩
  intro i j S hij hclosed
  let swap := Equiv.swap i j
  let f (x : V) : Fin 4 := if x ∈ S then swap (c x) else c x
  have boundary {x y : V} (hxy : G.Adj x y) (hx : x ∈ S) (hy : y ∉ S) :
      swap (c x) ≠ c y := by
    intro heq
    by_cases hi : c x = i
    · have hj : c y = j := by simpa [swap, hi] using heq.symm
      exact hy (hclosed x hx y hxy (Or.inl ⟨hi, hj⟩))
    · by_cases hj : c x = j
      · have hi' : c y = i := by simpa [swap, hj] using heq.symm
        exact hy (hclosed x hx y hxy (Or.inr ⟨hj, hi'⟩))
      · exact c.valid hxy (by simpa [swap, Equiv.swap_apply_of_ne_of_ne hi hj] using heq)
  have valid {x y : V} (hxy : G.Adj x y) : f x ≠ f y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simpa [f, hx, hy] using (fun h => c.valid hxy (swap.injective h) :
        swap (c x) ≠ swap (c y))
    · simpa [f, hx, hy] using boundary hxy hx hy
    · simpa [f, hx, hy] using (boundary hxy.symm hy hx).symm
    · simpa [f, hx, hy] using c.valid hxy
  let c' := SimpleGraph.Coloring.mk f valid
  let D : ℤ := (j.val : ℤ) - i.val
  let low (x : V) : ℤ := if x ∈ S ∧ c x = i then D else 0
  let high (x : V) : ℤ := if x ∈ S ∧ c x = j then D else 0
  have hne : i ≠ j := ne_of_lt hij
  have pointwise (x : V) : ((f x).val : ℤ) + high x = ((c x).val : ℤ) + low x := by
    by_cases hx : x ∈ S
    · by_cases hi : c x = i
      · simp [f, swap, low, high, D, hx, hi, hne]
      · by_cases hj : c x = j
        · simp [f, swap, low, high, D, hx, hj, hne.symm]
        · simp [f, swap, low, high, hx, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
    · simp [f, low, high, hx]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun x _ => pointwise x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have sumIndicator (k : Fin 4) :
      (∑ x, if x ∈ S ∧ c x = k then D else 0) =
        ((S.filter fun x => c x = k).card : ℤ) * D := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter fun x => x ∈ S ∧ c x = k) =
        S.filter (fun x => c x = k) := by
      ext x
      simp
    rw [hfilter]
    simp
  rw [show (∑ x, low x) = _ from sumIndicator i,
      show (∑ x, high x) = _ from sumIndicator j] at hsum
  have hmin := Nat.find_min' hex (show P (cost c') from ⟨c', rfl⟩)
  rw [← hc] at hmin
  have hcost : (∑ x, ((c x).val : ℤ)) ≤ ∑ x, ((f x).val : ℤ) := by
    exact_mod_cast hmin
  have hD : 0 < D := by
    dsimp [D]
    exact sub_pos.mpr (by exact_mod_cast (show i.val < j.val from hij))
  by_contra! hlt
  have hprod := mul_lt_mul_of_pos_right
    (show ((S.filter fun x => c x = i).card : ℤ) <
      ((S.filter fun x => c x = j).card : ℤ) by exact_mod_cast hlt) hD
  omega
