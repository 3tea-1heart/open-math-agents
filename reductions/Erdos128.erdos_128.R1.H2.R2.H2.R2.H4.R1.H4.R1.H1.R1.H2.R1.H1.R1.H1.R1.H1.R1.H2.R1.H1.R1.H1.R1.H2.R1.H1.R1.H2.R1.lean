import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! Separate the two energy bands of the normalized cycle-cut statement. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (x : Fin 7 → ℚ),
    let E := ∑ i, x i * x (i+1)
    let K (i : Fin 7) := x i + x (i+2) + x (i+4)
    (∀ i, 0 < x i) → (∑ i,x i) = 1 → x 4 ≤ x 0 → 0 < E →
    11/200 ≤ E → E ≤ 17/200 →
    (∀ i, x i + x (i+2) ≤ 1/2) → (∀ i, K i ≤ K 0) → K 0 ≤ 13/20 →
    ∃ (p : Fin 7) (a : Fin 7 → Bool),
      a p = false ∧
      let A := ∑ i, if a i then x i else 0
      let v (i : Fin 7) := if i = p then 1/2-A else if a i then x i else 0
      A ≤ 1/2 ∧ 1/2 ≤ A + x p ∧
      (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) ≤ 1/5 * E
 
def H2 : Prop :=
  ∀ (x : Fin 7 → ℚ),
    let E := ∑ i, x i * x (i+1)
    let K (i : Fin 7) := x i + x (i+2) + x (i+4)
    (∀ i, 0 < x i) → (∑ i,x i) = 1 → x 4 ≤ x 0 → 0 < E →
    17/200 ≤ E → E ≤ 1/10 →
    (∀ i, x i + x (i+2) ≤ 1/2) → (∀ i, K i ≤ K 0) → K 0 ≤ 13/20 →
    ∃ (p : Fin 7) (a : Fin 7 → Bool),
      a p = false ∧
      let A := ∑ i, if a i then x i else 0
      let v (i : Fin 7) := if i = p then 1/2-A else if a i then x i else 0
      A ≤ 1/2 ∧ 1/2 ≤ A + x p ∧
      (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) ≤ 6/25 * E
 
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 x j
  fin_cases j
  · exact h1 x
  · exact h2 x

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
