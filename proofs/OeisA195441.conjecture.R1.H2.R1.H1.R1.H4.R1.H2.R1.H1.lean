import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1

-- Proof of OeisA195441.conjecture.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1
-- Source: https://oeis.org/A195441

/-!
Every prime `q` with `300 < q ≤ 600` and `q % 30 = 1` lies in `{331, 421, 541, 571}`.
We witness `p = 7` for `q ∈ {331, 571}` and `p = 17` for `q ∈ {421, 541}`.
-/

private lemma prime_mem_four {q : ℕ} (hlo : 300 < q) (hhi : q ≤ 600) (hp : q.Prime)
    (hm : q % 30 = 1) : q = 331 ∨ q = 421 ∨ q = 541 ∨ q = 571 := by
  have hk : q = 301 ∨ q = 331 ∨ q = 361 ∨ q = 391 ∨ q = 421 ∨
      q = 451 ∨ q = 481 ∨ q = 511 ∨ q = 541 ∨ q = 571 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hp (by norm_num)
  · exact Or.inl rfl
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro q r i j hlo hhi hqp _ hm _ _ _ _
  rcases prime_mem_four hlo hhi hqp hm with rfl | rfl | rfl | rfl
  · refine ⟨7, by norm_num, by norm_num, ?_⟩
    simp only [Nat.reduceSub]
    have h1 : (7 : ℕ).digits 329 = [0, 5, 6] := by
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      simp
    rw [h1]; norm_num
  · refine ⟨17, by norm_num, by norm_num, ?_⟩
    simp only [Nat.reduceSub]
    have h1 : (17 : ℕ).digits 419 = [11, 7, 1] := by
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      simp
    rw [h1]; norm_num
  · refine ⟨17, by norm_num, by norm_num, ?_⟩
    simp only [Nat.reduceSub]
    have h1 : (17 : ℕ).digits 539 = [12, 14, 1] := by
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      simp
    rw [h1]; norm_num
  · refine ⟨7, by norm_num, by norm_num, ?_⟩
    simp only [Nat.reduceSub]
    have h1 : (7 : ℕ).digits 569 = [2, 4, 4, 1] := by
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      simp
    rw [h1]; norm_num
