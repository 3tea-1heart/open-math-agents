import OMAReductions.R_oeis_a381464_R2_H1_R1_H2_R1

-- Credit: @yi908478-oss
-- Source: https://oeis.org/A381464 and @MBimrose's arithmetic reduction.
-- One of the four shapes was treated separately in #375871 by
-- Sudharsan Rajendiran. Here the same root works for both offsets.
namespace TwoOffsets300

private def solutions (q r t : ℕ) : Prop :=
  (q = 3 ∧ r = 4 ∧ t = 6) ∨ (q = 12 ∧ r = 14 ∧ t = 48)

private def row (q r : ℕ) : Prop :=
  let v := q * r^2
  let t := Nat.sqrt v
  (t*(t+1) = v ∨ t*(t+2) = v) → solutions q r t

private instance rowDecidable (q r : ℕ) : Decidable (row q r) := by
  unfold row solutions
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem table :
    ∀ i < 299, row (i+2) (i+2+1) ∧ row (i+2) (i+2+2) := by
  decide +kernel

private theorem root {t v : ℕ} (h : t*(t+1) = v ∨ t*(t+2) = v) :
    Nat.sqrt v = t := by
  rcases h with h | h
  · rw [← h, Nat.mul_add, Nat.mul_one]
    exact Nat.sqrt_add_eq t (Nat.le_add_right _ _)
  · rw [← h, Nat.mul_add, Nat.mul_two]
    exact Nat.sqrt_add_eq t le_rfl

theorem classify (q r t : ℕ) (hu : q ≤ 300) (hl : 2 ≤ q)
    (hr : r = q + 1 ∨ r = q + 2)
    (ht : t*(t+1) = q*r^2 ∨ t*(t+2) = q*r^2) :
    (q = 3 ∧ r = 4 ∧ t = 6) ∨ (q = 12 ∧ r = 14 ∧ t = 48) := by
  have h := table (q-2) (by omega)
  rw [Nat.sub_add_cancel hl] at h
  have hk : row q r := by
    rcases hr with rfl | rfl
    · exact h.1
    · exact h.2
  unfold row at hk
  dsimp only at hk
  rw [root ht] at hk
  exact hk ht

end TwoOffsets300

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1_H2_R1.H1 :=
  TwoOffsets300.classify
