import OMAReductions.R_opg_strong_5_cycle_double_cover_conjecture_R2_H1_R1

-- Step opg-strong-5-cycle-double-cover-conjecture.R2.H1.R1.H2: hypothesis H2 of reduction opg-strong-5-cycle-double-cover-conjecture.R2.H1.R1
-- Credit: @meat-daemon-404
-- H2 := ∀ (n m : ℕ), 300 < n → 6 ≤ n → n ≤ 36 → Even n → 3 * n = 2 * m →     ∀ (ends : Fin m → Sym2 (Fin n)),       (∀ e, ¬ (ends e).IsDiag) →       (∀ v, (Finset.univ.filter (fun e => v ∈ ends e)).card = 3) →       Bridgeless ends →       (∀ u v : Fin n, Relation.ReflTransGen (fun a b => ∃ e : Fin m, ends e = s(a, b)) u v) →       ¬ (∃ c : Fin m → Fin 3, ∀ (e₁ e₂ : Fin m) (v : Fin n),           e₁ ≠ e₂ → v ∈ ends e₁ → v ∈ ends e₂ → c e₁ ≠ c e₂) →       ∀ C : Finset (Fin m), IsCircuit ends C →         ∃ D : Fin 5 → Finset (Fin m), (∀ i, IsEven ends (D i)) ∧           (∀ e, (Finset.univ.filter (fun i => e ∈ D i)).card = 2) ∧ ∃ i, C ⊆ D i

-- Source: https://lefttosolve.com/r/150890#reductions/opg-strong-5-cycle-double-cover-conjecture.R2.H1.R1.lean
-- The parent already restricts the order to at most 36.
theorem OMA.solution : OMA.R_opg_strong_5_cycle_double_cover_conjecture_R2_H1_R1.H2 := by
  intro n m large _ small
  exact False.elim ((by decide : ¬ (300 : ℕ) < 36) (lt_of_lt_of_le large small))
