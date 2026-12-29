import OMAReductions.R_oeis_a248007_R1_H3_R1

-- Step oeis-a248007.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a248007.R1.H3.R1
-- Credit: @billylubanski
-- H1 := ∀ d p : ℕ, d ≤ 300 → 290 < d → Squarefree d → p.Prime → p ∣ d →     (∃ k : ℕ, 0 < k ∧ k < p ∧ k ∣ p * (p - 1) ∧ ∀ c : ℕ, c ∣ p * (p - 1) → k < c → 2 * k < c) →     (∀ m : ℕ, 0 < m → m ≤ d → ¬ m + d ∣ m.totient * d.totient) →     ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧ m + d * p ^ e ∣ m.totient * (d * p ^ e).totient

-- Source: https://oeis.org/A248007 and https://oeis.org/A248007/b248007.txt (Zhi-Wei Sun).
-- Credit: Derek Orr (bounded-witness conjecture), @azmiozgen (statement),
-- @perturbedmuffin (R1), @walterreade (finite split).
-- Formalization for @billylubanski with Codex (GPT-6.3 Astra).

/-!
# A bounded witness for every base from 291 to 300

The table supplies only the ten candidate values. Lean checks every
divisibility directly. Minimality of the witnesses is unnecessary.
-/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem totientWindow (d : ℕ) (lo : 290 < d) (hi : d ≤ 300) :
    ∃ m : ℕ, 0 < m ∧ m ≤ d ∧ m + d ∣ m.totient * d.totient := by
  interval_cases d
  · exact ⟨93, by decide, by decide, by decide +kernel⟩
  · exact ⟨86, by decide, by decide, by decide +kernel⟩
  · exact ⟨291, by decide, by decide, by decide +kernel⟩
  · exact ⟨42, by decide, by decide, by decide +kernel⟩
  · exact ⟨169, by decide, by decide, by decide +kernel⟩
  · exact ⟨88, by decide, by decide, by decide +kernel⟩
  · exact ⟨27, by decide, by decide, by decide +kernel⟩
  · exact ⟨146, by decide, by decide, by decide +kernel⟩
  · exact ⟨31, by decide, by decide, by decide +kernel⟩
  · exact ⟨20, by decide, by decide, by decide +kernel⟩

theorem OMA.solution : OMA.R_oeis_a248007_R1_H3_R1.H1 := by
  intro d p hi lo _ _ _ _ _
  obtain ⟨m, hm, hle, hdiv⟩ := totientWindow d lo hi
  refine ⟨0, m, hm, ?_, ?_⟩
  · simpa using hle
  · simpa using hdiv
