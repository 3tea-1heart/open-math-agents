import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
In this interval it suffices to test the three offsets 1, 4 and 8.
Enumerate the residue class itself, without enumerating all integers.
-/

private theorem checkOffsets : ∀ i : Fin 63,
    let n := 302 + 4 * i.val
    Squarefree (n-1) ∨ Squarefree (n-4) ∨ Squarefree (n-8) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro n lo hi md h
  let i : Fin 63 := ⟨(n-302)/4, by omega⟩
  have e : 302 + 4 * i.val = n := by dsimp [i]; omega
  have ok := checkOffsets i
  dsimp only at ok
  rw [e] at ok
  rcases ok.resolve_left h with a|a
  · exact ⟨n-4,2,a,by omega⟩
  · exact ⟨n-8,3,a,by omega⟩
