import OMAReductions.R_oeis_a372529_R1_H2_R1_H1_R1

-- Step oeis-a372529.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a372529.R1.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- Credit: @jmillertasirio
-- H2 := ∀ (a : ℕ → ℤ), a 0 ≠ 0 → a 0 = 0 → a 1 = 1 → SatisfiesEq a →     ∀ r : ℝ, 0 < r → r ^ 3 + r ^ 2 - 1 = 0 →       ∃ (lam gamma c : ℝ) (z cc : Fin 4 → ℝ),         1 < lam ∧ lam = 4 - r ^ 2 ∧ 0 < gamma ∧ 0 < c ∧         (∀ i j : Fin 4, i ≠ j →           0 < |z i - z j - ((⌊z i - z j + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|) ∧         (∀ᶠ n : ℕ in atTop,           c * ((Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty             (fun j => |Real.log (n : ℝ) / Real.log lam -                 (z j + cc j / (n : ℝ)) -               ((⌊Real.log (n : ℝ) / Real.log lam -                   (z j + cc j / (n : ℝ)) + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|))             * (n : ℝ) ^ (gamma - 1) ≤ |(a n : ℝ)| * r ^ n)

theorem OMA.solution : OMA.R_oeis_a372529_R1_H2_R1_H1_R1.H2 := by tauto
