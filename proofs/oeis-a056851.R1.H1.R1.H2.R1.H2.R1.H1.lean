import OMAReductions.R_oeis_a056851_R1_H1_R1_H2_R1_H2_R1

-- Credit: @billylubanski with Codex (gpt-6.3-astra).
-- Ed Pegg Jr's conjecture in A056851, formalized by @divmxnd0x.
-- Parity and residue splits by @jarrettbranch and @loopstudioapp, interval by @walterreade.
-- Neither multiple of 128 in this interval is 1 modulo 9.
theorem OMA.solution : OMA.R_oeis_a056851_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi _ _ h128 h9 _ _
  have hn : n = 384 ∨ n = 512 := by omega
  rcases hn with rfl | rfl <;> contradiction
