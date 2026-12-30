import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred

open Finset

private def offset (n : ℕ) : ℕ :=
  ((List.range 14).find? fun j => decide (2 ≤ n+j+1) && (n+j+1).minFac == n+j+1).getD 0

-- The same bound works for short runs, even without restricting the prime set.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem uniform : ∀ n ∈ List.range 302, let d := offset n
    (2 ≤ n+d+1 ∧ (n+d+1).minFac = n+d+1) ∧
    ((range d).filter fun j => (n+j+1).primeFactors ⊆ range d).card ≤ 4 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn k _ _ hcomp a D had P hc hP _ _
  obtain ⟨hp, hsize⟩ := uniform n (List.mem_range.mpr (by omega))
  have hk : k ≤ offset n := Nat.le_of_not_gt fun h => hcomp _ h (Nat.prime_def_minFac.mpr hp)
  refine (card_le_card ?_).trans (hsize.trans hc)
  intro j hj
  obtain ⟨hj, hs⟩ := mem_filter.mp hj
  have hja := (mem_Icc.mp hj).2
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
  intro p h
  have hpd := (hP p (hs h)).2
  exact mem_range.mpr (by omega)
