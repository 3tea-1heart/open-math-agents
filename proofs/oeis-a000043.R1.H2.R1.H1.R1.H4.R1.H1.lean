import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1

-- Source: https://oeis.org/A000043 (Thomas Ordowski's conjecture)
-- See also https://oeis.org/A001567 for the least base-two pseudoprime.
-- Credit: @PythonProgrammer77

-- The small divisibility condition alone is strong enough in this range.
set_option maxRecDepth 4000 in
private theorem small_converse :
    ∀ k : Fin 341, 1 < k.val → k.val ∣ 2^k.val - 2 → k.val.Prime := by
  decide +kernel

private theorem first_exception : IsLeast {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ k ∣ 2^k - 2} 341 := by
  constructor
  · exact ⟨by decide, by decide +kernel, by decide +kernel⟩
  · intro k hk
    exact le_of_not_gt fun h => hk.2.1 (small_converse ⟨k,h⟩ hk.1 hk.2.2)

private theorem lower_bound (k : ℕ) (lo : 1 < k) (hn : ¬ k.Prime)
    (hd : k ∣ 2^k - 2) : 341 ≤ k :=
  first_exception.2 (show k ∈ {j : ℕ | 1 < j ∧ ¬ j.Prime ∧ j ∣ 2^j - 2} from ⟨lo, hn, hd⟩)

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro k lo hi _ hn _ _ hd
  have := lower_bound k lo hn hd
  omega
