import OMAReductions.R_Erdos495_erdos_495_R1

/-!
Split H1 at α = 0.
-/

namespace OMA.R_Erdos495_erdos_495_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ α β : ℝ, α ≤ 0 → (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * α)) →
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * β)) →
    (∀ a b c : ℤ, (a : ℝ) + b * α + c * β = 0 → a = 0 ∧ b = 0 ∧ c = 0) →
    IsAlgebraic ℚ α → IsAlgebraic ℚ β →
    liminf (fun n : ℕ ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) atTop = 0

def H2 : Prop :=
  ∀ α β : ℝ, 0 < α → (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * α)) →
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * β)) →
    (∀ a b c : ℤ, (a : ℝ) + b * α + c * β = 0 → a = 0 ∧ b = 0 ∧ c = 0) →
    IsAlgebraic ℚ α → IsAlgebraic ℚ β →
    liminf (fun n : ℕ ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) atTop = 0

theorem main : H1 → H2 → OMA.R_Erdos495_erdos_495_R1.H1 := by
  intro h1 h2 α β
  rcases le_or_gt α 0 with hle | hgt
  · exact h1 α β hle
  · exact h2 α β hgt

end OMA.R_Erdos495_erdos_495_R1_H1_R1
