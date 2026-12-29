import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! Split the normalized cut bound at maximum independent triple mass one half. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (x : Fin 7 → ℚ),
    let E := ∑ i, x i * x (i+1)
    let K (i : Fin 7) := x i + x (i+2) + x (i+4)
    (∀ i, 0 < x i) → (∑ i,x i) = 1 → x 4 ≤ x 0 → 0 < E →
    0 ≤ E → E ≤ 1/3 →
    (∀ i, x i + x (i+2) ≤ 1/2) → (∀ i, K i ≤ K 0) → K 0 ≤ 21/25 → K 0 ≤ 1/2 →
    ∃ (p : Fin 7) (a : Fin 7 → Bool),
      a p = false ∧
      let A := ∑ i, if a i then x i else 0
      let v (i : Fin 7) := if i = p then 1/2-A else if a i then x i else 0
      A ≤ 1/2 ∧ 1/2 ≤ A + x p ∧
      (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) ≤ 29/100 * E

def H2 : Prop :=
  ∀ (x : Fin 7 → ℚ),
    let E := ∑ i, x i * x (i+1)
    let K (i : Fin 7) := x i + x (i+2) + x (i+4)
    (∀ i, 0 < x i) → (∑ i,x i) = 1 → x 4 ≤ x 0 → 0 < E →
    0 ≤ E → E ≤ 1/3 →
    (∀ i, x i + x (i+2) ≤ 1/2) → (∀ i, K i ≤ K 0) → K 0 ≤ 21/25 → 1/2 ≤ K 0 →
    ∃ (p : Fin 7) (a : Fin 7 → Bool),
      a p = false ∧
      let A := ∑ i, if a i then x i else 0
      let v (i : Fin 7) := if i = p then 1/2-A else if a i then x i else 0
      A ≤ 1/2 ∧ 1/2 ≤ A + x p ∧
      (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) ≤ 29/100 * E

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro low high x
  dsimp only
  intro hp hm ho he hl hu hpair hmax hb
  by_cases h : x 0 + x 2 + x 4 ≤ 1/2
  · exact low x hp hm ho he hl hu hpair hmax hb h
  · exact high x hp hm ho he hl hu hpair hmax hb (le_of_lt (lt_of_not_ge h))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
