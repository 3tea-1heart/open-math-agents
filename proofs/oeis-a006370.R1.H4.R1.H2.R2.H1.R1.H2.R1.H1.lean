import OMAReductions.R_oeis_a006370_R1_H4_R1_H2_R2_H1_R1_H2_R1

-- Step oeis-a006370.R1.H4.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a006370.R1.H4.R1.H2.R2.H1.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 0 < k → collatzStep^[k] n = n →     ∃ i : ℕ, collatzStep^[i] n < 31

def OMA_run : ℕ → ℕ → Bool
  | 0, x => decide (x < 31)
  | f + 1, x => decide (x < 31) || OMA_run f (OMA.S_oeis_a006370.collatzStep x)

theorem OMA_run_spec : ∀ f x, OMA_run f x = true → ∃ i, OMA.S_oeis_a006370.collatzStep^[i] x < 31
  | 0, x, h => ⟨0, by simpa [OMA_run] using h⟩
  | f + 1, x, h => by
    simp only [OMA_run, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := OMA_run_spec f _ h
      exact ⟨i + 1, by rwa [Function.iterate_succ_apply]⟩

theorem OMA_all : (List.range' 301 300).all (OMA_run 130) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a006370_R1_H4_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n k h1 h2 _ _
  exact OMA_run_spec 130 n (List.all_eq_true.mp OMA_all n (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

