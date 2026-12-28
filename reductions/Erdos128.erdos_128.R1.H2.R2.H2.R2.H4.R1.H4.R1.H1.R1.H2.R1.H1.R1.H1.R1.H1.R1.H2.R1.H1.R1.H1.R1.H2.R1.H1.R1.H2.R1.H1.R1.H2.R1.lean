import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-! Bound the cycle energy from below in two intervals for the maximum triple mass. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (x : Fin 7 → ℚ),
    let E := ∑ i, x i * x (i+1)
    let K (i : Fin 7) := x i + x (i+2) + x (i+4)
    (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → x 4 ≤ x 0 →
    (∀ i, x i + x (i+2) ≤ 1/2) → (∀ i, K i ≤ K 0) →
    1/2 ≤ K 0 → K 0 ≤ 13/20 → K 0 ≤ 23/40 → 7/80 ≤ E

def H2 : Prop :=
  ∀ (x : Fin 7 → ℚ),
    let E := ∑ i, x i * x (i+1)
    let K (i : Fin 7) := x i + x (i+2) + x (i+4)
    (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → x 4 ≤ x 0 →
    (∀ i, x i + x (i+2) ≤ 1/2) → (∀ i, K i ≤ K 0) →
    1/2 ≤ K 0 → K 0 ≤ 13/20 → 23/40 ≤ K 0 → 7/80 ≤ E

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro low high x
  dsimp only
  intro hp hm ho _ _ hE hpair hmax hcap hhalf
  have hn (i : Fin 7) : 0 ≤ x i := (hp i).le
  have hbound : 7/80 ≤ ∑ i, x i * x (i+1) := by
    rcases le_total (x 0 + x 2 + x 4) (23/40 : ℚ) with h | h
    · exact low x hn hm ho hpair hmax hhalf hcap h
    · exact high x hn hm ho hpair hmax hhalf hcap h
  exact False.elim (by linarith only [hbound, hE])

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
