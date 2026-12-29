import OMAReductions.R_oeis_a372529_R1_H2_R1

/-!
Split H2 by a 0 = 0 vs a 0 ≠ 0.
-/

namespace OMA.R_oeis_a372529_R1_H2_R1_H2_R1

open Filter OMA.S_oeis_a372529
open scoped Topology

def H1 : Prop :=
  ∀ (a : ℕ → ℤ), a 0 = 0 → a 0 = 0 → a 1 = 1 → SatisfiesEq a →
    ∀ (r lam gamma c : ℝ), 0 < r → r ^ 3 + r ^ 2 - 1 = 0 →
      lam = 4 - r ^ 2 → 0 < gamma → 0 < c →
      ∀ (z cc : Fin 4 → ℝ),
        (∀ i j : Fin 4, i ≠ j →
          0 < |z i - z j - ((⌊z i - z j + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|) →
        (∀ᶠ n : ℕ in atTop,
          c * ((Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
            (fun j => |Real.log (n : ℝ) / Real.log lam -
                (z j + cc j / (n : ℝ)) -
              ((⌊Real.log (n : ℝ) / Real.log lam -
                  (z j + cc j / (n : ℝ)) + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|))
            * (n : ℝ) ^ (gamma - 1) ≤ |(a n : ℝ)| * r ^ n) →
        ∃ C K : ℝ, 0 < C ∧ K < 1 + gamma ∧
          ∀ᶠ n : ℕ in atTop,
            C * (n : ℝ) ^ (-K) ≤
              ((Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
                (fun j => |Real.log (n : ℝ) / Real.log lam -
                    (z j + cc j / (n : ℝ)) -
                  ((⌊Real.log (n : ℝ) / Real.log lam -
                      (z j + cc j / (n : ℝ)) + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|))

def H2 : Prop :=
  ∀ (a : ℕ → ℤ), a 0 ≠ 0 → a 0 = 0 → a 1 = 1 → SatisfiesEq a →
    ∀ (r lam gamma c : ℝ), 0 < r → r ^ 3 + r ^ 2 - 1 = 0 →
      lam = 4 - r ^ 2 → 0 < gamma → 0 < c →
      ∀ (z cc : Fin 4 → ℝ),
        (∀ i j : Fin 4, i ≠ j →
          0 < |z i - z j - ((⌊z i - z j + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|) →
        (∀ᶠ n : ℕ in atTop,
          c * ((Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
            (fun j => |Real.log (n : ℝ) / Real.log lam -
                (z j + cc j / (n : ℝ)) -
              ((⌊Real.log (n : ℝ) / Real.log lam -
                  (z j + cc j / (n : ℝ)) + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|))
            * (n : ℝ) ^ (gamma - 1) ≤ |(a n : ℝ)| * r ^ n) →
        ∃ C K : ℝ, 0 < C ∧ K < 1 + gamma ∧
          ∀ᶠ n : ℕ in atTop,
            C * (n : ℝ) ^ (-K) ≤
              ((Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
                (fun j => |Real.log (n : ℝ) / Real.log lam -
                    (z j + cc j / (n : ℝ)) -
                  ((⌊Real.log (n : ℝ) / Real.log lam -
                      (z j + cc j / (n : ℝ)) + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|))

theorem main : H1 → H2 → OMA.R_oeis_a372529_R1_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 = 0
  · exact h1 a h
  · exact h2 a (h)

end OMA.R_oeis_a372529_R1_H2_R1_H2_R1
