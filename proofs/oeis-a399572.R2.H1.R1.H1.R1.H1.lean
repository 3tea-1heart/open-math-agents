import OMAReductions.R_oeis_a399572_R2_H1_R1_H1_R1

/-!
# The small first coordinate for triangular Padovan numbers

Credit: @mjkang-estrella

Ali Ashter, https://oeis.org/A399572 .
Lean statement by @keiichisince1986-bot.
Uses the norm-one descent and coefficient interpretation by @icypeppers
in https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399572.R2.lean .
-/

open OMA.S_oeis_a399572

private theorem past_limit (n : ℕ) : 300 < padovan (27 + n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => decide +kernel
    | j + 3 =>
      rw [← Nat.add_assoc, padovan]
      exact lt_of_lt_of_le (ih j (by omega)) (Nat.le_add_left _ _)

private theorem small_test (i : Fin 27) :
    let v := padovan i ^ 2 + 2 * padovan (i.val + 2) * padovan (i.val + 1)
    (8*v+1).sqrt ^ 2 = 8*v+1 → v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 28 ∨ v = 465 := by
  revert i
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a399572_R2_H1_R1_H1_R1.H1 := by
  intro a b c k ha _ _ _ _ _ _ hn hk
  obtain ⟨n, rfl, rfl, rfl⟩ := OMA.R_oeis_a399572_R2.norm_one_orbit a b c hn
  have h : n < 27 := by
    by_contra! hh
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
    exact (past_limit n).not_ge ha
  let v := padovan n ^ 2 + 2 * padovan (n+2) * padovan (n+1)
  have hv : 8*v+1 = (2*k+1)^2 := by
    dsimp [v]
    linear_combination 4 * hk
  have ht : Nat.sqrt (8*v+1) ^ 2 = 8*v+1 := by rw [hv, pow_two (2*k+1), Nat.sqrt_eq, pow_two]
  rcases small_test ⟨n,h⟩ ht with e|e|e|e|e <;>
    simp [e]

