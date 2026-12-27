import OMAReductions.R_wp_fatou_conjecture_R2_H2_R1

/-!
Split H1 at c.re = 0.
-/

namespace OMA.R_wp_fatou_conjecture_R2_H2_R1_H1_R1

open OMA.S_wp_fatou_conjecture
open Filter Topology Bornology

def H1 : Prop :=
  ∀ c : ℂ, c.re ≤ 0 → c ∈ interior {u : ℂ | IsBounded (Set.range fun k => (quadMap u)^[k] 0)} →
    1 / 4 ≤ ‖c‖ →
    MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0) →
    (∀ j p : ℕ, 0 < p → (quadMap c)^[j + p] 0 ≠ (quadMap c)^[j] 0) →
    c ∈ closure {u : ℂ | IsHyperbolicParam u}

def H2 : Prop :=
  ∀ c : ℂ, 0 < c.re → c ∈ interior {u : ℂ | IsBounded (Set.range fun k => (quadMap u)^[k] 0)} →
    1 / 4 ≤ ‖c‖ →
    MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0) →
    (∀ j p : ℕ, 0 < p → (quadMap c)^[j + p] 0 ≠ (quadMap c)^[j] 0) →
    c ∈ closure {u : ℂ | IsHyperbolicParam u}

theorem main : H1 → H2 → OMA.R_wp_fatou_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 c
  rcases le_or_gt c.re 0 with hle | hgt
  · exact h1 c hle
  · exact h2 c hgt

end OMA.R_wp_fatou_conjecture_R2_H2_R1_H1_R1
