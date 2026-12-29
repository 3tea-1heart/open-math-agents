import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H1_R1_H2_R1

open SimpleGraph Matrix Polynomial Finset
open Fin.NatCast

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → (∀ x, 3 ≤ G.degree x) → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (¬ cycleGraph 4 ⊑ G) → 2*Fintype.card V < 3*(univ.filter (fun x => G.degree x=3)).card →
    ∀ (k : ℕ) (u : ℕ → V), 3 ≤ k →
    (∀ j : ℕ, 2 ≤ j → 12*Fintype.card V < 2^(2^j)+10 → k ≤ j+1) →
    (∀ a, u (a+2^k)=u a) → (∀ a, G.Adj (u a) (u (a+1))) → (∀ a, u a≠u (a+2)) →
    (∃ d : ℕ, 3 ≤ d ∧ 2*d < 2^k ∧ (∀ r : ℕ, d≠2^r) ∧ cycleGraph d ⊑ G) →
    (∀ j : ℕ, 2 ≤ j → j < k → ∀ a, u (a+2^j)=u a → u (a+(2^j-1))=u (a+1)) →
    ∀ (j a : ℕ), 3 ≤ j → j < k → u (a+2^j)=u a → u (a+(2^j-1))=u (a+1) →
    (j=3 → cycleGraph 3 ⊑ G ∨
      ∃ p : Fin 6 ↪ V, (∀ i, p i=u (a+1+i.val)) ∧ (∀ i, G.Adj (p i) (p (i+1))) ∧
        G.Adj (u a) (p 0) ∧ u a≠p 1 ∧ u a≠p 5) →
    (∀ i : ℕ, 2 ≤ i → i < j → ∀ b, u (b+2^i)≠u b) →
    ∃ s : ℕ, 2 ≤ s ∧ cycleGraph (2^s) ⊑ G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → (∀ x, 3 ≤ G.degree x) → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (¬ cycleGraph 4 ⊑ G) → 2*Fintype.card V < 3*(univ.filter (fun x => G.degree x=3)).card →
    ∀ (k : ℕ) (u : ℕ → V), 3 ≤ k →
    (∀ j : ℕ, 2 ≤ j → 12*Fintype.card V < 2^(2^j)+10 → k ≤ j+1) →
    (∀ a, u (a+2^k)=u a) → (∀ a, G.Adj (u a) (u (a+1))) → (∀ a, u a≠u (a+2)) →
    (∃ d : ℕ, 3 ≤ d ∧ 2*d < 2^k ∧ (∀ r : ℕ, d≠2^r) ∧ cycleGraph d ⊑ G) →
    (∀ j : ℕ, 2 ≤ j → j < k → ∀ a, u (a+2^j)=u a → u (a+(2^j-1))=u (a+1)) →
    ∀ (j a : ℕ), 3 ≤ j → j < k → u (a+2^j)=u a → u (a+(2^j-1))=u (a+1) →
    (j=3 → cycleGraph 3 ⊑ G ∨
      ∃ p : Fin 6 ↪ V, (∀ i, p i=u (a+1+i.val)) ∧ (∀ i, G.Adj (p i) (p (i+1))) ∧
        G.Adj (u a) (p 0) ∧ u a≠p 1 ∧ u a≠p 5) →
    (∀ i : ℕ, 2 ≤ i → i < j → ∀ b, u (b+2^i)≠u b) →
    ∃ s : ℕ, 2 ≤ s ∧ cycleGraph (2^s) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H1_R1_H2_R1
