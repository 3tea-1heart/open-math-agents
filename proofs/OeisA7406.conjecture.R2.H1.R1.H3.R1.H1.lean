import OMAReductions.R_OeisA7406_conjecture_R2_H1_R1_H3_R1

-- Source: https://oeis.org/A007406
-- Credit: @PythonProgrammer77
private def squareSum254 : ℕ → ℚ
  | 0 => 0
  | n + 1 => squareSum254 n + 1 / ((n + 1 : ℕ) : ℚ)^2

private theorem sum254 (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)^2) = squareSum254 n := by
  induction n with
  | zero => simp [squareSum254]
  | succ i ih => rw [Finset.sum_Icc_succ_top (by omega), ih, squareSum254]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem table254 : ∀ p : Fin 301, p.val.Prime →
    ∀ n : Fin 301, 0 < n.val → n.val < p.val →
    ¬ p.val ^ 3 ∣ (squareSum254 n.val).num.natAbs := by
  decide +kernel

private theorem range254 (p n : ℕ) (hp : p ≤ 300) (prime : p.Prime)
    (hn : 0 < n) (hlt : n < p) : ¬ p^3 ∣ OeisA7406.a n := by
  unfold OeisA7406.a
  rw [sum254]
  exact table254 ⟨p, by omega⟩ prime ⟨n, by omega⟩ hn hlt

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R2_H1_R1_H3_R1.H1 := by
  intro p t hp prime _ ht hlt _ _
  exact range254 p t hp prime (by omega) (by omega)
