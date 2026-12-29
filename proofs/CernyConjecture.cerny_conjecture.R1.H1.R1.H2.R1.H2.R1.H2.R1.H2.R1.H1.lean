import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ {α σ : Type} [Fintype σ] [DecidableEq σ] (M : DFA α σ), Fintype.card σ ≤ 10 → 13 ≤ Fintype.card σ → M.IsSynchronizing →     (∀ x y, ∃ w : List α, M.evalFrom x w = y) →     (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧       w.length ≤ Fintype.card σ) →     (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →     (∀ p : List α,       2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2 →       ¬ ∃ x y z : σ, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →     (∀ a : α, 7 ≤ (univ.image (fun q => M.step q a)).card) →     (45 ≤ Fintype.card σ → ∀ a : α, 8 ≤ (univ.image (fun q => M.step q a)).card) →     (∀ v : List α, 12*v.length + 11*Fintype.card σ - 34 ≤ (Fintype.card σ - 1)^2 →       6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →     (¬ ∃ b : α, ∀ x y : σ, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y) →     (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧       ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →     (∀ a : α, ¬ Function.Bijective (fun q => M.step q a)) →     ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro α σ _ _ M h1 h2
  omega
