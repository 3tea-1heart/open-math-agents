import OMAReductions.R_oeis_a186265_R2_H2_R1_H2_R1

-- Source: https://oeis.org/A186265 (Benoit Cloitre).
-- Extends the bounded cutoff argument of @remuonageru and @xmx-114514
-- in oeis-a186265.R2.H1.R1.H1 and oeis-a186265.R2.H2.R1.H1.
open OMA.S_oeis_a186265

/- Every zero strictly after 300 through the endpoint gives a prime after adding two.
    The endpoint itself is also a zero, so an adjacent pair cannot straddle it. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2600000 in
private lemma upper_certificate :
    u 617 = 0 ∧ ∀ i ∈ Finset.Ioc 300 617, u i = 0 → Nat.Prime (i + 2) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a186265_R2_H2_R1_H2_R1.H1 := by
  intro x y hlo hhi _ _ hxy _ hy gap _ _
  have bound : y ≤ 617 := by
    by_contra! late
    exact gap 617 (by omega) late upper_certificate.1
  exact upper_certificate.2 y (Finset.mem_Ioc.mpr ⟨hlo.trans hxy, bound⟩) hy
