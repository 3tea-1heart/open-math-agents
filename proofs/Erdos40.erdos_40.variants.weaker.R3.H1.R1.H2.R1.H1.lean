import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1_H2_R1

-- Step Erdos40.erdos_40.variants.weaker.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos40.erdos_40.variants.weaker.R3.H1.R1.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ (B : Set ℕ) (T : Finset ℕ) (r : ℕ), (∃ N : ℕ, ∀ n ≥ N, ∀ U : Finset ℕ, U ⊆ T →     (∀ u ∈ U, ∃ b ∈ B, u + b = n) → U.card ≤ r) →   ∃ M : ℕ, ∀ m ≥ M, T.card * (B ∩ Icc 1 (2*m)).ncard ≤ (2*r+1)*m

/-- Double counting.  Write `T.card * #(B ∩ [1, 2m])` as the number of pairs
`(u, b) ∈ T × (B ∩ [1, 2m])` and sort the pairs by their sum `n = u + b < X`,
where `X = 2m + max T + 1`.  A fibre injects into `T` through `u` (since
`b = n - u`), so it has at most `T.card` points, and for `n ≥ N` it injects into
`{u ∈ T | ∃ b ∈ B, u + b = n}`, which has at most `r` points by hypothesis.
Hence the count is at most `N * T.card + r * X`, which is at most
`(2r + 1) m` once `m ≥ T.card * N + r * (max T + 1)`. -/
theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1_H2_R1.H1 := by
  classical
  intro B T r ⟨N, hN⟩
  set t0 := T.sup id with ht0
  refine ⟨T.card * N + r * (t0 + 1), fun m hm => ?_⟩
  set Bm : Finset ℕ := (Finset.Icc 1 (2 * m)).filter (· ∈ B) with hBm
  have hcard : (B ∩ Set.Icc 1 (2 * m)).ncard = Bm.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [hBm, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc]
    tauto
  rw [hcard, ← Finset.card_product]
  set X := 2 * m + t0 + 1 with hX
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1 + p.2)
      ((T ×ˢ Bm : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ((Finset.range X : Finset ℕ) : Set ℕ) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    have h1 : p.1 ≤ t0 := Finset.le_sup (f := id) hp.1
    have h2 : p.2 ≤ 2 * m := by
      have h := hp.2
      rw [hBm, Finset.mem_filter, Finset.mem_Icc] at h
      exact h.1.2
    rw [Finset.mem_coe, Finset.mem_range]
    show p.1 + p.2 < X
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hinj : ∀ n : ℕ, Set.InjOn Prod.fst
      (((T ×ˢ Bm).filter (fun p : ℕ × ℕ => p.1 + p.2 = n) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro n p hp q hq h
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    have h' : p.2 = q.2 := by omega
    exact Prod.ext h h'
  have hfib : ∀ n ∈ Finset.range X,
      ((T ×ˢ Bm).filter (fun p : ℕ × ℕ => p.1 + p.2 = n)).card
        ≤ (if n < N then T.card else 0) + r := by
    intro n _
    by_cases hn : n < N
    · rw [if_pos hn]
      have : ((T ×ˢ Bm).filter (fun p : ℕ × ℕ => p.1 + p.2 = n)).card ≤ T.card := by
        apply Finset.card_le_card_of_injOn Prod.fst _ (hinj n)
        intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      omega
    · rw [if_neg hn, zero_add]
      set U := T.filter (fun u => ∃ b ∈ B, u + b = n) with hU
      have hUr : U.card ≤ r := by
        apply hN n (by omega) U (Finset.filter_subset _ _)
        intro u hu
        rw [hU, Finset.mem_filter] at hu
        exact hu.2
      refine le_trans ?_ hUr
      apply Finset.card_le_card_of_injOn Prod.fst _ (hinj n)
      intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      have hb : p.2 ∈ B := by
        have h := hp.1.2
        rw [hBm, Finset.mem_filter] at h
        exact h.2
      rw [Finset.mem_coe, hU, Finset.mem_filter]
      exact ⟨hp.1.1, p.2, hb, hp.2⟩
  refine le_trans (Finset.sum_le_sum hfib) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hf : ((Finset.range X).filter (fun n => n < N)).card ≤ N := by
    calc ((Finset.range X).filter (fun n => n < N)).card ≤ (Finset.range N).card := by
          apply Finset.card_le_card
          intro n hn
          rw [Finset.mem_filter] at hn
          rw [Finset.mem_range]
          exact hn.2
      _ = N := Finset.card_range N
  have h3 : ((Finset.range X).filter (fun n => n < N)).card * T.card ≤ N * T.card :=
    Nat.mul_le_mul_right _ hf
  have h4 : N * T.card + X * r ≤ (2 * r + 1) * m := by
    rw [hX]
    nlinarith [hm]
  omega
