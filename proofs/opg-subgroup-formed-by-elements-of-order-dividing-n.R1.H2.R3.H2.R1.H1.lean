import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3_H2_R1

/-!
Step opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R3.H2.R1.H1:
Every integer n with 1 < n <= 10 is either squarefree (2, 3, 5, 6, 7, 10) or a prime power
(4, 8, 9). Since n divides Nat.card G = Fintype.card G <= 10 and 0 < Fintype.card G, the
hypotheses 1 < n, not Squarefree n, not IsPrimePow n, and n | Nat.card G are vacuous.
-/

private lemma squarefree_of_le_ten {n : ℕ} (h : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨k, hk⟩
  have hn0 : 0 < n := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hle : n ≤ 10 := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    omega
  have hp2 : 2 ≤ p := hp.two_le
  have hple : p ≤ 3 := by nlinarith
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases p <;> omega

private lemma isPrimePow_four : IsPrimePow (4 : ℕ) :=
  ⟨2, 2, Nat.prime_two.prime, by decide, by norm_num⟩

private lemma isPrimePow_eight : IsPrimePow (8 : ℕ) :=
  ⟨2, 3, Nat.prime_two.prime, by decide, by norm_num⟩

private lemma isPrimePow_nine : IsPrimePow (9 : ℕ) :=
  ⟨3, 2, Nat.prime_three.prime, by decide, by norm_num⟩

theorem OMA.solution :
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3_H2_R1.H1 := by
  intro G _ _ n hcard hn1 hnsq hnpp hdvd _ _ _ _ _ _ _ _ _ _ _
  exfalso
  have hpos : 0 < Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hle : n ≤ 10 := by
    have h1 : n ≤ Nat.card G := Nat.le_of_dvd hpos hdvd
    rw [Nat.card_eq_fintype_card] at h1
    omega
  interval_cases n
  · exact hnsq (squarefree_of_le_ten (by omega))
  · exact hnsq (squarefree_of_le_ten (by omega))
  · exact hnpp isPrimePow_four
  · exact hnsq (squarefree_of_le_ten (by omega))
  · exact hnsq (squarefree_of_le_ten (by omega))
  · exact hnsq (squarefree_of_le_ten (by omega))
  · exact hnpp isPrimePow_eight
  · exact hnpp isPrimePow_nine
  · exact hnsq (squarefree_of_le_ten (by omega))
