import OMAReductions.R_wp_fatou_conjecture_R1_H2_R1_H2_R1

/-!
Split H2 at c.re = 0.
-/

namespace OMA.R_wp_fatou_conjecture_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_fatou_conjecture
open Filter Topology Bornology

def H1 : Prop :=
  ∀ c : ℂ, c.re ≤ 0 → ‖c‖ ≤ 2 → 0 ≤ c.im →
    c ∈ interior {u : ℂ | ¬ Tendsto (fun k => (quadMap u)^[k] 0) atTop (cobounded ℂ)} →
    ¬ MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0) →
    c ∈ closure {u : ℂ | ∃ p z, IsAttractingCycle (quadMap u) p z ∧
      ∃ j, Tendsto (fun k => (quadMap u)^[j + p * k] 0) atTop (𝓝 z)}

def H2 : Prop :=
  ∀ c : ℂ, 0 < c.re → ‖c‖ ≤ 2 → 0 ≤ c.im →
    c ∈ interior {u : ℂ | ¬ Tendsto (fun k => (quadMap u)^[k] 0) atTop (cobounded ℂ)} →
    ¬ MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0) →
    c ∈ closure {u : ℂ | ∃ p z, IsAttractingCycle (quadMap u) p z ∧
      ∃ j, Tendsto (fun k => (quadMap u)^[j + p * k] 0) atTop (𝓝 z)}

theorem main : H1 → H2 → OMA.R_wp_fatou_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 c
  rcases le_or_gt c.re 0 with hle | hgt
  · exact h1 c hle
  · exact h2 c hgt

end OMA.R_wp_fatou_conjecture_R1_H2_R1_H2_R1_H2_R1
