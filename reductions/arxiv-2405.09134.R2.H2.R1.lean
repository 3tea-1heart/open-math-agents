import OMAReductions.R_arxiv_2405_09134_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2405_09134_R2_H2_R1

open OMA.S_arxiv_2405_09134
open Finset Filter Topology

def H1 : Prop :=
  ∀ n t : ℕ, n ≤ 300 → 6 ≤ n → (n = 6 → t < 10) → n ≤ t → 2*t < n*(n-1) →
    ∃ (f : C(Realization n t, Realization n (↑(t+1 : ℕ) : ℝ)))
      (g : C(Realization n (↑(t+1 : ℕ) : ℝ), Realization n t)),
      (ContinuousMap.id _).Homotopic (g.comp f)

variable {n : ℕ} {r : ℝ}

def H2 : Prop :=
  ∀ n t : ℕ, 300 < n → 6 ≤ n → (n = 6 → t < 10) → n ≤ t → 2*t < n*(n-1) →
    ∃ (f : C(Realization n t, Realization n (↑(t+1 : ℕ) : ℝ)))
      (g : C(Realization n (↑(t+1 : ℕ) : ℝ), Realization n t)),
      (ContinuousMap.id _).Homotopic (g.comp f)

variable {n : ℕ} {r : ℝ}

theorem main : H1 → H2 → OMA.R_arxiv_2405_09134_R2.H2 := by
  intro h1 h2 n t
  by_cases h : n ≤ 300
  · exact h1 n t h
  · exact h2 n t (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2405_09134_R2_H2_R1
