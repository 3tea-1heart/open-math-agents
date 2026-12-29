import OMAReductions.R_Erdos263_erdos_263_parts_i_R4_H1_R2

-- Step Erdos263.erdos_263.parts.i.R4.H1.R2.H1: hypothesis H1 of reduction Erdos263.erdos_263.parts.i.R4.H1.R2
-- Credit: @minimumnz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e4a7745d62b4774b1eecd6414b12b9777f6bb75/reductions/Erdos263.erdos_263.parts.i.R4.H1.R2.lean#L830-L832
-- The original proof and credit are in the imported reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e4a7745d62b4774b1eecd6414b12b9777f6bb75/reductions/Erdos263.erdos_263.parts.i.R4.H1.R2.lean#L4
-- This step applies that proof directly. The rounded orbit cases remain separate.
-- H1 := ∀ b D m : ℕ → ℕ,     (∀ n, m (n+1) + D n = b n * m n) →     (∀ n, D (n+1) = D n * b n) →     (∀ n, 0 < D n) → (∀ n, 0 < m n) →     Tendsto b atTop atTop →     Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1) →     (∀ A L : ℕ, ∃ n ≥ L, A < m n) →     (∀ K : ℕ, ∃ L x p : ℕ, 0 < p ∧ ∀ n ≥ L, ∀ t : ℕ,       m n < x + t * p ∨ x + t * p + K ≤ m n) ∧     (∀ K U : ℕ, ∃ n ≥ U, ∀ r : ℤ,       (m (n+1) : ℤ) ∣ (b n : ℤ)^2 - r → (K : ℤ) < |r|)

theorem OMA.solution : OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R2.H1 := by
  exact OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R2.obstruction

