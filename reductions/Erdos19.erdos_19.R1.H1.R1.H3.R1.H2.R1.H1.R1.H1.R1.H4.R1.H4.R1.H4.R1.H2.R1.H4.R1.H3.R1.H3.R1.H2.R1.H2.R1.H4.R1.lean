import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1`

Splits `2 <= W0` into class 15 (`H1`), class 14 (`H2`), and class 16 (`H3`).
-/

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-- `H1`: class 15. -/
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
  (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card = 2 →
  (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card = 0 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B
/-- `H2`: class 14. -/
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
  (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card = 2 →
  (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card ≠ 0 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B
/-- `H3`: class 16. -/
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
  3 ≤ (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 L L3 _hsize hlin _hcov _hMcore _hL3lo hL3hi _hLlo _hLhi _hW12 hb4 hn4 hno3 _hno6 hno7 hw2
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  have hw2' : 2 ≤ (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card := hw2
  by_cases h2e : (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card = 2
  · by_cases hd0 : (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card = 0
    · exact h1 L hlin hL3hi hb4 hn4 hno3 hno7 h2e hd0
    · exact h2 L hlin hL3hi hb4 hn4 hno3 hno7 h2e hd0
  · have h3ge : 3 ≤ (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card := by omega
    exact h3 L hlin hL3hi hb4 hn4 hno3 hno7 h3ge

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

end
