import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-! Split the scalar cut bounds into the first two energy bands and the last four. -/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (l r h E : ℚ) (j : Fin 6),
    let S := 1-l-r
    let e₀ := ![0,1/10,11/200,17/200,11/200,13/200] j
    let e₁ := ![11/200,8/25,17/200,1/10,13/200,1/10] j
    let α := ![29/100,29/100,1/5,6/25,11/40,29/100] j
    let k := ![0,0,0,0,13/20,13/20] j
    j.val < 2 →
    (3/13 : ℚ) ≤ l → l ≤ r → (7/25 : ℚ) ≤ r → r ≤ 69/200 →
    (1/2 : ℚ) ≤ l+r → l+r ≤ 5/8 → h = min (1/2) (2*l) → r < h → S < h →
    (∀ (P Q G z : ℚ),
      (h-l)/S ≤ P → (h-r)/S ≤ Q → (h-S)/l ≤ G → z ≤ (1/50 : ℚ)*l/(h-r) →
      (1/50 : ℚ)/P + (1/50 : ℚ)/Q + z
        + (1-(2-4*α+(2*α-1)/P+2*α*P)-2*α*Q)*E < 1/9 ∧
      (1/50 : ℚ)-G*(1/9-z-(1/50 : ℚ)/Q) < (1-G*(1-2*α*Q))*E) →
    e₀*S^2 ≤ E → E ≤ e₁*S^2 → k*S ≤ l → False

def H2 : Prop :=
  ∀ (l r h E : ℚ) (j : Fin 6),
    let S := 1-l-r
    let e₀ := ![0,1/10,11/200,17/200,11/200,13/200] j
    let e₁ := ![11/200,8/25,17/200,1/10,13/200,1/10] j
    let α := ![29/100,29/100,1/5,6/25,11/40,29/100] j
    let k := ![0,0,0,0,13/20,13/20] j
    2 ≤ j.val →
    (3/13 : ℚ) ≤ l → l ≤ r → (7/25 : ℚ) ≤ r → r ≤ 69/200 →
    (1/2 : ℚ) ≤ l+r → l+r ≤ 5/8 → h = min (1/2) (2*l) → r < h → S < h →
    (∀ (P Q G z : ℚ),
      (h-l)/S ≤ P → (h-r)/S ≤ Q → (h-S)/l ≤ G → z ≤ (1/50 : ℚ)*l/(h-r) →
      (1/50 : ℚ)/P + (1/50 : ℚ)/Q + z
        + (1-(2-4*α+(2*α-1)/P+2*α*P)-2*α*Q)*E < 1/9 ∧
      (1/50 : ℚ)-G*(1/9-z-(1/50 : ℚ)/Q) < (1-G*(1-2*α*Q))*E) →
    e₀*S^2 ≤ E → E ≤ e₁*S^2 → k*S ≤ l → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro firstBands lastBands l r h E j
  by_cases hj : j.val < 2
  · exact firstBands l r h E j hj
  · exact lastBands l r h E j (Nat.le_of_not_gt hj)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
