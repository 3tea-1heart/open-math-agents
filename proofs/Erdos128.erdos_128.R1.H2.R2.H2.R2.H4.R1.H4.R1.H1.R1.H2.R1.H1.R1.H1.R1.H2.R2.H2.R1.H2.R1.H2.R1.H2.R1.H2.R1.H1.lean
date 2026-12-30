import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! A cyclic shift attains at least the average weight. -/

open Finset
open scoped BigOperators

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro w k
  let pattern : Fin 8 → Finset (Fin 7) :=
    ![∅, {0}, {0,2}, {0,2,4}, {0,1,3,5}, {0,1,2,4,5},
      {0,1,2,3,4,5}, univ]
  let J := pattern k
  have hc : J.card = k.val := by
    have hh : ∀ x : Fin 8, (pattern x).card = x.val := by decide +revert
    exact hh k
  have he : (∑ i ∈ J, ∑ j ∈ J, if i+1=j∨j+1=i then (1:ℕ) else 0) =
      2*(if k.val=7 then 7 else 2*k.val-7) := by
    have hh : ∀ x : Fin 8,
        (∑ i ∈ pattern x, ∑ j ∈ pattern x, if i+1=j∨j+1=i then (1:ℕ) else 0) =
          2*(if x.val=7 then 7 else 2*x.val-7) := by decide +revert
    exact hh k
  have hs : (∑ t : Fin 7, ∑ i ∈ J, w (t+i)) = k.val*(∑ i,w i) := by
    rw [Finset.sum_comm]
    have hh (i : Fin 7) : (∑ t : Fin 7, w (t+i)) = ∑ t,w t :=
      Equiv.sum_comp (Equiv.addRight i) w
    simp only [hh, Finset.sum_const, nsmul_eq_mul, hc]
    rfl
  have hgood : ∃ t : Fin 7, k.val*(∑ i,w i) ≤ 7*(∑ i ∈ J,w (t+i)) := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 7)))
      Finset.univ_nonempty (fun t _ => h t)
    rw [← Finset.mul_sum, hs, Finset.sum_const, nsmul_eq_mul] at hlt
    simp at hlt
  obtain ⟨t, ht⟩ := hgood
  let I := J.map (Equiv.addLeft t).toEmbedding
  have happly (i : Fin 7) : (Equiv.addLeft t).toEmbedding i = t+i := rfl
  refine ⟨I, (Finset.card_map _).trans hc, ?_, ?_⟩
  · simpa only [I, Finset.sum_map, happly,
      add_assoc, add_right_inj] using he
  · simpa only [I, Finset.sum_map, happly] using ht
