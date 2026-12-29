import OMAReductions.R_mo_262380_R1_H3_R1

-- Step mo-262380.R1.H3.R1.H1: hypothesis H1 of reduction mo-262380.R1.H3.R1
-- Credit: @benfavre
-- H1 := ∀ (P : ℤ[X]), P.natDegree ≤ 3 → P.Monic → Irreducible P → 7 ≤ P.natDegree →     (∀ m : ℕ, 0 < m → ¬P ∣ X^m-1) →     ∀ N : ℕ, (∀ k ≥ N, ¬P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) →     ∀ k : ℕ, 5 ≤ k → k < N → ∀ G : ℤ[X], G.Monic → 7 ≤ G.natDegree →       Odd (G.coeff 1) → (∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) ≠ P^2*G

theorem OMA.solution : OMA.R_mo_262380_R1_H3_R1.H1 := by
  intro P hle _ _ hge
  omega

