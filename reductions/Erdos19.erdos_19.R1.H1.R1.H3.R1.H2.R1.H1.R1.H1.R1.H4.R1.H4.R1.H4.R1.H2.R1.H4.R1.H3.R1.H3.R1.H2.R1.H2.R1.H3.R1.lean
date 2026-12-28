import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1`

Splits `W0 = 1` into classes 11..12 (`H1`), class 10 (`H2`), class 9 (`H3`), and class 13 (`H4`).
-/

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-- `H1`: classes 11..12. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  L3.card ≤ 13 → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card = 1 →
  (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card ≠ 0 →
  (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card ≠ 2 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B
/-- `H2`: class 10. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  L3.card ≤ 13 → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card = 1 →
  (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card = 2 →
  ¬ (∃ b ∈ L, b.card = 4 ∧ ∀ v ∈ b, 2 ≤ d4 v) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B
/-- `H3`: class 9. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  L3.card ≤ 13 → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card = 1 →
  (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card = 2 →
  (∃ b ∈ L, b.card = 4 ∧ ∀ v ∈ b, 2 ≤ d4 v) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B
/-- `H4`: class 13. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  L3.card ≤ 13 → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card = 1 →
  (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card = 0 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 L L3 _hsize hlin _hcov _hMcore _hL3lo hL3hi _hLlo _hLhi _hW12 hb4 hn4 hno3 _hno6 hno7 hw1
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  by_cases hd0 : (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card = 0
  · exact h4 L hlin hL3hi hb4 hn4 hno3 hno7 hw1 hd0
  · by_cases hd2 : (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card = 2
    · by_cases ha : (∃ b ∈ L, b.card = 4 ∧ ∀ v ∈ b, 2 ≤ d4 v)
      · exact h3 L hlin hL3hi hb4 hn4 hno3 hno7 hw1 hd2 ha
      · exact h2 L hlin hL3hi hb4 hn4 hno3 hno7 hw1 hd2 ha
    · exact h1 L hlin hL3hi hb4 hn4 hno3 hno7 hw1 hd0 hd2

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

end
