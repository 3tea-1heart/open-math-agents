import OMAReductions.R_mo_177894_R2_H1_R2

-- Step mo-177894.R2.H1.R2.H1
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/177894

open Finset OMA.S_mo_177894

/-- Sum the two orientations of every pair, adding the diagonal separately. -/
private lemma lower_order {n m : ℕ} {e : Fin n → Fin n → Prop} [DecidableRel e]
    (ht : IsTournament e) (Y : Finset (Fin n)) (hne : Y.Nonempty)
    (h : ∀ y ∈ Y, m ≤ (Y.filter fun z => e z y).card) : 2 * m + 1 ≤ Y.card := by
  let a (x y : Fin n) : ℕ := if e x y then 1 else 0
  have lo : Y.card * m ≤ ∑ y ∈ Y, ∑ x ∈ Y, a x y := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => by simpa only [card_filter, a] using h y hy
  have total :
      (∑ y ∈ Y, ∑ x ∈ Y, a x y) + (∑ y ∈ Y, ∑ x ∈ Y, a y x) + Y.card =
        Y.card * Y.card := by
    have row (y) (hy : y ∈ Y) :
        (∑ x ∈ Y, a x y) + (∑ x ∈ Y, a y x) + 1 = Y.card := by
      calc
        _ = ∑ x ∈ Y, (a x y + a y x + if x = y then 1 else 0) := by
          simp [sum_add_distrib, hy]
        _ = ∑ _x ∈ Y, 1 := by
          apply sum_congr rfl
          intro x _
          by_cases hxy : x = y
          · simp [hxy, a, ht.1]
          · by_cases he : e y x <;> simp [a, hxy, ht.2 x y hxy, he]
        _ = Y.card := by simp
    simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] using sum_congr
      (s₁ := Y) rfl row
  rw [sum_comm (s := Y) (t := Y) (f := fun y x => a y x)] at total
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hne)
  rw [mul_add, mul_one, mul_left_comm]
  omega

theorem OMA.solution : OMA.R_mo_177894_R2_H1_R2.H1 := by
  intro n t b e _ ht ht0 hb X hX h
  let P (S : Finset (Fin n)) := X.filter fun z => ∀ s ∈ S, e z s
  have empty : P ∅ = X := by simp [P]
  have base (S : Finset (Fin n)) (hs : S ⊆ X) (hc : S.card ≤ t) : b ≤ (P S).card := by
    rcases S.eq_empty_or_nonempty with rfl | hn
    · obtain ⟨x, hx⟩ := hX
      rw [empty]
      exact (h {x} (singleton_subset_iff.mpr hx) (singleton_nonempty x)
        (by rw [card_singleton]; omega)).trans (card_le_card (filter_subset _ _))
    · exact h S hs hn hc
  -- An additional constraint y changes P S into its induced predecessors of y.
  have bound (i : ℕ) (S : Finset (Fin n)) (hs : S ⊆ X) (hc : S.card + i ≤ t) :
      (b + 1) * 2 ^ i ≤ (P S).card + 1 := by
    induction i generalizing S with
    | zero =>
        simpa using Nat.add_le_add_right (base S hs (by omega)) 1
    | succ i ih =>
        let m := (b + 1) * 2 ^ i - 1
        have hp := card_pos.mp (hb.trans_le (base S hs (by omega)))
        have hm : 2 * m + 1 ≤ (P S).card := by
          apply lower_order ht _ hp
          intro y hy
          have hyX := (mem_filter.mp hy).1
          have sub : P (insert y S) ⊆ (P S).filter fun z => e z y := by
            intro z hz
            rcases mem_filter.mp hz with ⟨hzX, hz'⟩
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hzX, fun s hs' =>
                hz' s (mem_insert_of_mem hs')⟩, hz' y (mem_insert_self _ _)⟩
          have hsize := card_insert_le y S
          have hstep := ih _ (insert_subset hyX hs) (by omega)
          exact le_trans (Nat.sub_le_iff_le_add.mpr hstep) (card_le_card sub)
        rw [pow_succ, ← mul_assoc]
        dsimp [m] at hm
        omega
  simpa only [empty] using bound t ∅ (empty_subset _) (by simp)
