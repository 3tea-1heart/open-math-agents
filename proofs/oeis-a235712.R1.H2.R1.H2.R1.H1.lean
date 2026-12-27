import OMAReductions.R_oeis_a235712_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
private theorem obstruction {q : ℕ} {x : ℕ} (h : IsSquare (x : ZMod q)) :
    jacobiSym (x : ℤ) q ≠ -1 := by
  intro e
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one e
  simpa using h

set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_oeis_a235712_R1_H2_R1_H2_R1.H1 := by
  intro q hp hmax hmin hres s t u
  have h2 := obstruction (x := 2) s
  have h33 := obstruction (x := 33) t
  have h129 := obstruction (x := 129) u
  have candidates : ∀ i : Fin 301, let n := i.val; n % 5 = 4 → 7 ≤ n → Nat.Prime n →
      n = 19 ∨ n = 29 ∨ n = 59 ∨ n = 79 ∨ n = 89 ∨ n = 109 ∨ n = 139 ∨ n = 149 ∨ n = 179 ∨ n = 199 ∨ n = 229 ∨ n = 239 ∨ n = 269 := by
    decide +kernel
  rcases candidates ⟨q, by omega⟩ hres hmin hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h2 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h33 (by norm_num)).elim
  · exact (h33 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h129 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h129 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
