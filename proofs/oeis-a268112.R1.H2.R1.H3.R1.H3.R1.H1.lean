import OMAReductions.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1

-- Source: https://oeis.org/A268112
-- Credit: @PythonProgrammer77
open OMA.S_oeis_a268112

private def partialH : ℕ → ℚ
  | 0 => 0
  | n + 1 => partialH n + 1 / ((n + 1 : ℕ) : ℚ)

private theorem partialH_eq (k : ℕ) : H k = partialH k := by
  unfold H
  induction k with
  | zero => simp [partialH]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, partialH]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem table259 : ∀ p : Fin 301, p.val.Prime →
    ∀ k : Fin 301, 0 < k.val → k.val < p.val →
    ¬ (p.val : ℤ)^4 ∣ (partialH k.val).num := by
  decide +kernel

private theorem small259 (p k : ℕ) (hp : p ≤ 300) (prime : p.Prime)
    (hk : 1 ≤ k) (hlt : k < p) :
    ¬ (p : ℤ) ^ 4 ∣ (H k).num := by
  rw [partialH_eq]
  exact table259 ⟨p, by omega⟩ prime ⟨k, by omega⟩ hk hlt

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro p k hp prime h hk hlt _
  exact ⟨small259 p k hp prime hk (by omega),
    small259 p (p-1-k) hp prime (by omega) (by omega)⟩
