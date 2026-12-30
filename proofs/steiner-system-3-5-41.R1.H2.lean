import OMAReductions.R_steiner_system_3_5_41_R1

-- Step steiner-system-3-5-41.R1.H2: pair saturation
-- Credit: @jgsuresh
-- Reduction, ct_count and pair-counting argument due to @adamtaheri (DONE note #3313957).
-- https://github.com/adamtaheri/open-math-agents/blob/ee64bc8c351244d9b99ac681e5ec272db05b5d87/reductions/steiner-system-3-5-41.R1.lean

open Finset OMA.R_steiner_system_3_5_41_R1

/-- In a uniform triple packing, if the average pair degree hits the local
upper bound, then every pair attains that degree. -/
lemma OMA.pair_saturation (X : Finset ℕ) (B : Finset (Finset ℕ)) (k m : ℕ)
    (hb : ∀ b ∈ B, b ⊆ X ∧ b.card = k)
    (hpack : ∀ t ∈ X.powersetCard 3, (B.filter (fun b => t ⊆ b)).card ≤ 1)
    (hcap : X.card - 2 < (m + 1) * (k - 2))
    (hfull : B.card * k.choose 2 = X.card.choose 2 * m) :
    ∀ p ∈ X.powersetCard 2, (B.filter (fun b => p ⊆ b)).card = m := by
  have upper : ∀ p ∈ X.powersetCard 2, (B.filter (fun b => p ⊆ b)).card ≤ m := by
    intro p hp
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
    have h := Finset.sum_le_sum
      (s := (X.powersetCard 3).filter (fun t => p ⊆ t))
      (fun t ht => hpack t (mem_filter.mp ht).1)
    rw [ct_count X B k hb p (by omega), sum_const, smul_eq_mul, mul_one,
      card_filter_powersetCard_subset p X 3 hs (by omega), hc] at h
    change (B.filter (fun b => p ⊆ b)).card * (k - 2).choose 1 ≤ (X.card - 2).choose 1 at h
    rw [Nat.choose_one_right, Nat.choose_one_right] at h
    by_contra! hgt
    exact hcap.not_ge ((Nat.mul_le_mul_right (k - 2) hgt).trans h)
  apply (Finset.sum_eq_sum_iff_of_le upper).mp
  calc
    _ = ∑ b ∈ B, ((X.powersetCard 2).filter (fun p => p ⊆ b)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ _b ∈ B, k.choose 2 := by
      refine sum_congr rfl fun b hbB => ?_
      obtain ⟨hs, hc⟩ := hb b hbB
      have he : (X.powersetCard 2).filter (fun p => p ⊆ b) = b.powersetCard 2 := by
        ext p
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hs, h.2⟩, h.1⟩⟩
      rw [he, card_powersetCard, hc]
    _ = _ := by rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_powersetCard, hfull]

theorem OMA.solution : OMA.R_steiner_system_3_5_41_R1.H2 := by
  let X := Finset.Icc (1 : ℕ) 40
  have cx : X.card = 40 := by simp [X]
  intro B cb hb hpack
  apply OMA.pair_saturation X B 5 12 hb hpack
  · rw [cx]
    decide
  · rw [cx, cb]
    decide
