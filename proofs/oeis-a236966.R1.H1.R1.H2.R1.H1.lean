import OMAReductions.R_oeis_a236966_R1_H1_R1_H2_R1

-- Credit: @op200
-- Source: https://oeis.org/A236966

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a236966_R1_H1_R1_H2_R1.H1 := by
  intro q r hlo hhi hq hr hqr _ h1 h2 h4
  -- Enumerate the half-orders, grouping the six moduli by a working exponent.
  have cases : (q = 383 ∨ q = 587) ∨ (q = 467 ∨ q = 479 ∨ q = 503 ∨ q = 563) := by
    have table : ∀ n : Fin 300, 150 ≤ n.val → n.val.Prime → (2 * n.val + 1).Prime →
        (2 * n.val + 1) % 7 ≠ 1 → (2 * n.val + 1) % 7 ≠ 2 → (2 * n.val + 1) % 7 ≠ 4 →
        (n.val = 191 ∨ n.val = 293) ∨ (n.val = 233 ∨ n.val = 239 ∨ n.val = 251 ∨ n.val = 281) := by
      decide +kernel
    subst q
    have h := table ⟨r, by omega⟩ (show 150 ≤ r by omega) hr hq h1 h2 h4
    dsimp only at h
    omega
  have test (x : ZMod q) (hx : x ≠ 0) (he : x ^ (q / 2) ≠ 1) : ¬ IsSquare x := by
    let : Fact q.Prime := ⟨hq⟩
    exact mt (ZMod.euler_criterion q hx).mp he
  rcases cases with h | h
  · refine ⟨7, by decide, by omega, test _ ?_ ?_⟩
    all_goals rcases h with rfl | rfl <;> decide +kernel
  · refine ⟨5, by decide, by omega, test _ ?_ ?_⟩
    all_goals rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
