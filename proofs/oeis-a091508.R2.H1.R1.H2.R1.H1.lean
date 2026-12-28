import OMAReductions.R_oeis_a091508_R2_H1_R1_H2_R1

/-!
OEIS A091508, positive window density for the first 300 seeds.
MMace31 and StarrySky123123 verified first hits on other branches.
Here a bounded search supplies a hit, and William7743's regularity and
two-step return lemmas give a uniform density witness for recurrent values.
-/

open OMA.S_oeis_a091508 OMA.R_oeis_a091508_R2_H1_R1 Finset

-- Search from the current term x at index i, allowing at most t more steps.
private def visitsOne : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x == 1
  | t+1, i, x =>
    if x = 1 then true
    else
      let g := Nat.gcd (i+2) x
      visitsOne t (i+1) (if g = 1 then x + (i+2) else x / g)

private theorem sound (n t i : ℕ) (h : visitsOne t i (b n i) = true) :
    ∃ j, b n j = 1 := by
  induction t generalizing i with
  | zero => exact ⟨i, by simpa [visitsOne] using h⟩
  | succ t ih =>
    by_cases hit : b n i = 1
    · exact ⟨i, hit⟩
    apply ih (i+1)
    rw [b]
    simpa only [visitsOne, if_neg hit] using h

private theorem prefix_hits : ∀ s : Fin 300, visitsOne 135 0 (s.val+1) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a091508_R2_H1_R1_H2_R1.H1 := by
  intro n C bound pos recurrent
  have check := prefix_hits ⟨n-1, by omega⟩
  change visitsOne 135 0 (n-1+1) = true at check
  rw [Nat.sub_add_cancel pos] at check
  obtain ⟨j, hit⟩ := sound n 135 0 check
  -- A late non-unit term would exceed the fixed value C.
  obtain ⟨i, late, hi⟩ := recurrent (j+C)
  have hc : C = 1 := by
    rcases regular hit (show j ≤ i by omega) with h | h <;> omega
  rw [hc]
  refine ⟨2, by decide, fun L => ⟨j, 2*L, by omega, ?_⟩⟩
  apply Nat.mul_le_mul_left
  refine (card_range L).symm.le.trans ?_
  apply card_le_card_of_injOn (fun q => j+2*q)
  · intro q hq
    have := mem_range.mp hq
    refine mem_filter.mpr ⟨?_, even_returns hit q⟩
    change j+2*q ∈ Ico j (j+2*L)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro x _ y _ e
    change j+2*x = j+2*y at e
    omega
