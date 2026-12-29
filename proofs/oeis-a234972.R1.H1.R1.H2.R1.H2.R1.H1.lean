import OMAReductions.R_oeis_a234972_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 4096 in
private theorem filter_range : ∀ i : Fin 150,
    let r := i.val + 150
    let q := 2 * r + 1
    q.Prime → r.Prime → q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 → q ∈ [383, 467, 479, 503, 563, 587] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a234972_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro q r lo hi hq hr eq _ a b c _ _ _
  have mem : q ∈ [383, 467, 479, 503, 563, 587] := by
    have e : r - 150 + 150 = r := by omega
    have h := filter_range ⟨r - 150, by omega⟩
    simp only [e, ← eq] at h
    exact h hq hr a b c
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨7, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
  · refine ⟨7, by decide, by decide, ?_⟩
    unfold IsSquare
    decide +kernel
