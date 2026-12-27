import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos61.erdos_61.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos61.erdos_61.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @adavidzh

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 10 →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

def H2 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    10 < (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ∧
      (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 14 →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

def H3 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    14 < (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 H hprime
  by_cases h10 : (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 10
  · exact h1 H hprime h10
  · by_cases h14 : (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 14
    · exact h2 H hprime ⟨by omega, h14⟩
    · exact h3 H hprime (by omega)

end OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1
