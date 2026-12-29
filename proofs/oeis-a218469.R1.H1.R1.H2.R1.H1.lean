import OMAReductions.R_oeis_a218469_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Four choices for the smaller prime suffice, even without excluding
the inputs for which e-1 or e-3 is prime.
-/

private theorem fourChoices : ∀ i : Fin 125,
    let e := 310 + 2 * i.val
    ∃ a ∈ ([89, 3, 31, 7] : List ℕ), a.Prime ∧ 3 ≤ a ∧ a ≤ 89 ∧
      ((e-a).Prime ∨ (e-2-a).Prime) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a218469_R1_H1_R1_H2_R1.H1 := by
  intro e lo hi even _ _
  let i : Fin 125 := ⟨(e-310)/2, by omega⟩
  have eq : 310 + 2 * i.val = e := by dsimp [i]; omega
  have h := fourChoices i
  dsimp only at h
  rw [eq] at h
  obtain ⟨a,_,ha,low,high,pr|pr⟩ := h
  · exact ⟨a,e-a,ha,pr,low,by omega,.inl (by omega)⟩
  · exact ⟨a,e-2-a,ha,pr,low,by omega,.inr (by omega)⟩
